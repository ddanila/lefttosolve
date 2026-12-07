import MixedCoprimeMiddleRankComparison
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

open Module

namespace LeftToSolve.MO242299

private theorem equivariant_equiv_of_shared_complement
    {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (ρ : G →* V ≃ₗ[ZMod p] V) (D E K : Submodule (ZMod p) V)
    (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) (hE : ∀ g, ∀ v ∈ E, ρ g v ∈ E)
    (hK : ∀ g, ∀ v ∈ K, ρ g v ∈ K)
    (hDK : Disjoint D K) (hEK : Disjoint E K) (hs : D ⊔ K = E ⊔ K) :
    ∃ e : D ≃ₗ[ZMod p] E, ∀ g x,
      e ⟨ρ g x.val, hD g x.val x.property⟩ = ⟨ρ g (e x).val, hE g _ (e x).property⟩ := by
  let F := ZMod p
  let q (T : Submodule F V) : T →ₗ[F] V ⧸ K := K.mkQ.comp T.subtype
  have hq (T : Submodule F V) (h : Disjoint T K) : Function.Injective (q T) := by
    intro x y he
    have hh : x.val - y.val ∈ K := (Submodule.Quotient.eq K).mp he
    have hz : x.val - y.val ∈ (⊥ : Submodule F V) :=
      h.le_bot ⟨T.sub_mem x.property y.property, hh⟩
    exact Subtype.ext (sub_eq_zero.mp hz)
  have heq : LinearMap.range (q D) = LinearMap.range (q E) := by
    change LinearMap.range (K.mkQ.comp D.subtype) = LinearMap.range (K.mkQ.comp E.subtype)
    rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype, Submodule.range_subtype]
    have hmap : K.map K.mkQ = ⊥ := by
      apply le_antisymm _ bot_le
      rintro _ ⟨v, hv, rfl⟩
      exact LinearMap.mem_ker.mp (show v ∈ LinearMap.ker K.mkQ by rwa [Submodule.ker_mkQ])
    simpa only [Submodule.map_sup, hmap, sup_bot_eq] using congrArg (Submodule.map K.mkQ) hs
  let e := (LinearEquiv.ofInjective (q D) (hq D hDK)).trans
    ((LinearEquiv.ofEq _ _ heq).trans (LinearEquiv.ofInjective (q E) (hq E hEK)).symm)
  have hrel (x : D) : K.mkQ (e x).val = K.mkQ x.val := by
    have h := (LinearEquiv.ofInjective (q E) (hq E hEK)).apply_symm_apply
      ((LinearEquiv.ofEq _ _ heq) ((LinearEquiv.ofInjective (q D) (hq D hDK)) x))
    exact congrArg Subtype.val h
  refine ⟨e, fun g x => hq E hEK ?_⟩
  change K.mkQ (e ⟨ρ g x.val, hD g x.val x.property⟩).val = K.mkQ (ρ g (e x).val)
  rw [hrel]
  apply (Submodule.Quotient.eq K).mpr
  rw [← map_sub]
  exact hK g _ ((Submodule.Quotient.eq K).mp (hrel x).symm)

/-- The moving space is the sum of two equivariantly isomorphic planes. -/
def HasIsomorphicMovingPlanes {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) : Prop :=
    let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
    ∃ (D E : Submodule (ZMod p) V)
      (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) (hE : ∀ g, ∀ v ∈ E, ρ g v ∈ E),
      Module.finrank (ZMod p) D = 2 ∧ Module.finrank (ZMod p) E = 2 ∧
      Disjoint D E ∧ D ⊔ E = W ∧
      ∃ e : D ≃ₗ[ZMod p] E, ∀ g x,
        e ⟨ρ g x.val, hD g x.val x.property⟩ = ⟨ρ g (e x).val, hE g _ (e x).property⟩

open Classical in
/-- Three distinct invariant planes force two equivariantly isomorphic
complementary planes in a moving space of rank four. -/
theorem exists_equivariant_complementary_planes_of_two_lt_card
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype (⊤ : Subgroup G)]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V)
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker = 4)
    (hcount : 2 < Nat.card {D : Submodule (ZMod p) V //
      D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧ Module.finrank (ZMod p) D = 2 ∧
        ∀ g, ∀ v ∈ D, ρ g v ∈ D}) :
    HasIsomorphicMovingPlanes ρ := by
  unfold HasIsomorphicMovingPlanes
  let F := ZMod p
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  let I := {D : Submodule F V // D ≤ W ∧ Module.finrank F D = 2 ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  let : Fintype I := Fintype.ofFinite I
  have hi : 2 < Fintype.card I := by rw [← Nat.card_eq_fintype_card]; exact hcount
  let f : Fin 3 → I := (Fin.castLEEmb (Nat.succ_le_of_lt hi)).trans (Fintype.equivFin I).symm.toEmbedding
  have hf : Function.Injective f :=
    ((Fin.castLEEmb (Nat.succ_le_of_lt hi)).trans (Fintype.equivFin I).symm.toEmbedding).injective
  let D := f 0
  let E := f 1
  let C := f 2
  have hpair (X Y : I) (hn : X ≠ Y) : Disjoint X.val Y.val ∧ X.val ⊔ Y.val = W := by
    let A := X.val ⊓ Y.val
    have hA (g : G) (v : V) (hv : v ∈ A) : ρ g v ∈ A :=
      ⟨X.property.2.2 g v hv.1, Y.property.2.2 g v hv.2⟩
    have hlt : Module.finrank F A < 2 := by
      apply lt_of_le_of_ne ((Submodule.finrank_mono (inf_le_left : A ≤ X.val)).trans_eq X.property.2.1)
      intro he
      have hx := Submodule.eq_of_le_of_finrank_le (inf_le_left : A ≤ X.val)
        (X.property.2.1.trans he.symm).le
      have hy := Submodule.eq_of_le_of_finrank_le (inf_le_right : A ≤ Y.val)
        (Y.property.2.1.trans he.symm).le
      exact hn (Subtype.ext (hx.symm.trans hy))
    have hg := finrank_invariant_moving_section_ne_one hc hu ρ A X.val inf_le_left
      X.property.1 hA X.property.2.2
    rw [X.property.2.1] at hg
    change 2 - Module.finrank F A ≠ 1 at hg
    have hz : Module.finrank F A = 0 := by omega
    have hs := Submodule.finrank_sup_add_finrank_inf_eq X.val Y.val
    change Module.finrank F (X.val ⊔ Y.val : Submodule F V) + Module.finrank F A = _ at hs
    rw [X.property.2.1, Y.property.2.1, hz, add_zero] at hs
    exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hz),
      Submodule.eq_of_le_of_finrank_le (sup_le X.property.1 Y.property.1) (hw.trans hs.symm).le⟩
  have hDE := hpair D E (fun h => (by decide : (0 : Fin 3) ≠ 1) (hf h))
  have hCE := hpair C E (fun h => (by decide : (2 : Fin 3) ≠ 1) (hf h))
  have hCD := hpair C D (fun h => (by decide : (2 : Fin 3) ≠ 0) (hf h))
  obtain ⟨a, ha⟩ := equivariant_equiv_of_shared_complement ρ C.val D.val E.val
    C.property.2.2 D.property.2.2 E.property.2.2 hCE.1 hDE.1 (hCE.2.trans hDE.2.symm)
  obtain ⟨b, hb⟩ := equivariant_equiv_of_shared_complement ρ C.val E.val D.val
    C.property.2.2 E.property.2.2 D.property.2.2 hCD.1 hDE.1.symm
    (hCD.2.trans ((sup_comm E.val D.val).trans hDE.2).symm)
  refine ⟨D.val, E.val, D.property.2.2, E.property.2.2, D.property.2.1, E.property.2.1, hDE.1,
    hDE.2, a.symm.trans b, ?_⟩
  intro g x
  have he : a.symm ⟨ρ g x.val, D.property.2.2 g x.val x.property⟩ =
      ⟨ρ g (a.symm x).val, C.property.2.2 g _ (a.symm x).property⟩ := by
    apply a.injective
    rw [LinearEquiv.apply_symm_apply]
    have h := ha g (a.symm x)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  change b (a.symm ⟨ρ g x.val, _⟩) = ⟨ρ g (b (a.symm x)).val, _⟩
  rw [he, hb]

/-- In coefficient dimension four the central comparison holds in characteristic two or when no saturated moving space consists of two isomorphic invariant planes. -/
theorem coprime_restricted_comparison_of_relative_dimension_four_of_no_isomorphic_moving_planes
    {G E V T : Type*} [Group G] [Finite G] [Group E] [Finite E] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P)) (hu : (Nat.card P).Coprime (p - 1))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ x ∈ B.map S.rightHom, t * x = g)
    (hi : ((B.map S.rightHom).subgroupOf P).index = Nat.card T)
    (he : Nat.card {J : Subgroup P // (B.map S.rightHom).subgroupOf P ≤ J} ≤ Nat.card (Subgroup T))
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hplanes :
      let Y := (B.map S.rightHom).subgroupOf P
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
      p = 2 ∨ ∀ J : Subgroup P, Y ≤ J →
        let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
        ¬ HasIsomorphicMovingPlanes (saturatedProjectionAction ρ L J)) :
    let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let Y := (B.map S.rightHom).subgroupOf P
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let A := Multiplicative V ⋊[linearActionMulAut ρ] P
  let : Finite A := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, f, _⟩ := coprime_restricted_linear_interval S B P hc ht
  have hp (J : Subgroup P) (hYJ : Y ≤ J) :
      let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
      p = 2 ∨ saturatedMovingPlaneCount ρ L J ≤ 2 := by
    let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    rcases hplanes with h | h
    · exact Or.inl h
    right
    by_contra! hcount
    let M := invariantSpan (ρ.comp J.subtype) L
    let τ := saturatedProjectionAction ρ L J
    let W := (subgroup_average (⊤ : Subgroup J) τ).ker
    let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
    have hdiv : Nat.card J ∣ Nat.card P :=
      (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := P)).dvd
    have hcJ := hc.coprime_dvd_right hdiv
    have huJ := hu.coprime_dvd_left hdiv
    have hWle : Module.finrank (ZMod p) W ≤ 4 := by
      have hsurj := LinearMap.finrank_le_finrank_of_surjective (f := L.mapQ M LinearMap.id (le_invariantSpan _ _))
        (fun x => by obtain ⟨v, rfl⟩ := M.mkQ_surjective x; exact ⟨L.mkQ v, rfl⟩)
      exact ((Submodule.finrank_le W).trans hsurj).trans_eq hd
    by_cases hw : Module.finrank (ZMod p) W = 4
    · exact (h J hYJ) (exists_equivariant_complementary_planes_of_two_lt_card hcJ huJ τ hw hcount)
    · have hsmall : Module.finrank (ZMod p) W ≤ 3 := by omega
      let I := {D : Submodule (ZMod p) (V ⧸ M) //
        D ≤ W ∧ Module.finrank (ZMod p) D = 2 ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}
      have he (D : I) : D.val = W := by
        rcases small_moving_invariant_submodule_eq_bot_or_top hcJ huJ τ hsmall D.val
          D.property.1 D.property.2.2 with he | he
        · have hz := D.property.2.1
          rw [he, finrank_bot] at hz
          contradiction
        · exact he
      have hle : Nat.card I ≤ 1 := by
        simpa using Nat.card_le_card_of_injective (fun _ : I => ()) (fun D E _ =>
          Subtype.ext ((he D).trans (he E).symm))
      change 2 < Nat.card I at hcount
      omega
  obtain ⟨hcard, hcount⟩ := split_coprime_comparison_of_relative_dimension_ge_four hc hu Y ρ L hL
    (le_of_eq hd.symm) (fun J hJ _ => hp J hJ) hi he
  exact ⟨hcard.trans hidx, (Finite.card_le_of_embedding f).trans hcount⟩

/-- If the saturated moving rank fills the original coefficient quotient,
saturation adds nothing to the bottom subspace and the action has zero fixed space. -/
theorem full_saturated_moving_rank_forces_invariant_bottom
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (J : Subgroup G) [Fintype (⊤ : Subgroup J)] (hc : p.Coprime (Nat.card J))
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hw : Module.finrank (ZMod p)
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
      Module.finrank (ZMod p) (V ⧸ L)) :
    invariantSpan (ρ.comp J.subtype) L = L ∧
      linear_fixed_submodule (⊤ : Subgroup J) (saturatedProjectionAction ρ L J) = ⊥ := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule (⊤ : Subgroup J) τ
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hr := top_card_cast_ne_zero_of_coprime hc
  change Module.finrank F W = Module.finrank F (V ⧸ L) at hw
  have hsum : Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) :=
    Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
  have hL : L ≤ M := le_invariantSpan _ _
  have hq : Module.finrank F (V ⧸ M) ≤ Module.finrank F (V ⧸ L) :=
    LinearMap.finrank_le_finrank_of_surjective (f := L.mapQ M LinearMap.id hL)
      (fun x => by obtain ⟨v, rfl⟩ := M.mkQ_surjective x; exact ⟨L.mkQ v, rfl⟩)
  have he : Module.finrank F (V ⧸ M) = Module.finrank F (V ⧸ L) := by omega
  have hM : Module.finrank F M ≤ Module.finrank F L := by
    have h₁ := M.finrank_quotient_add_finrank
    have h₂ := L.finrank_quotient_add_finrank
    change Module.finrank F (V ⧸ M) + Module.finrank F M = Module.finrank F V at h₁
    change Module.finrank F (V ⧸ L) + Module.finrank F L = Module.finrank F V at h₂
    omega
  have hA : Module.finrank F A = 0 := by omega
  exact ⟨(Submodule.eq_of_le_of_finrank_le hL hM).symm, Submodule.finrank_eq_zero.mp hA⟩

/-- The diagonal of two isomorphic complementary planes supplies a third
invariant plane in their sum. -/
theorem two_lt_card_of_isomorphic_moving_planes
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (h : HasIsomorphicMovingPlanes ρ) :
    2 < Nat.card {D : Submodule (ZMod p) V //
      D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧ Module.finrank (ZMod p) D = 2 ∧
        ∀ g, ∀ v ∈ D, ρ g v ∈ D} := by
  classical
  let F := ZMod p
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  let I := {D : Submodule F V // D ≤ W ∧ Module.finrank F D = 2 ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  change 2 < Nat.card I
  obtain ⟨D, E, hD, hE, hd, he, hj, hs, e, hρ⟩ := h
  have hDle : D ≤ W := le_sup_left.trans (le_of_eq hs)
  have hEle : E ≤ W := le_sup_right.trans (le_of_eq hs)
  let f : D →ₗ[F] V := D.subtype + E.subtype.comp e.toLinearMap
  have hf : Function.Injective f := by
    intro x y heq
    have hh : x.val - y.val = (e y).val - (e x).val := by
      change x.val + (e x).val = y.val + (e y).val at heq
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using heq)
    have hz : x.val - y.val ∈ (⊥ : Submodule F V) :=
      hj.le_bot ⟨D.sub_mem x.property y.property, hh.symm ▸ E.sub_mem (e y).property (e x).property⟩
    exact Subtype.ext (sub_eq_zero.mp hz)
  let P := LinearMap.range f
  have hP : P ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact W.add_mem (hDle x.property) (hEle (e x).property)
  have hp : Module.finrank F P = 2 := (LinearEquiv.ofInjective f hf).finrank_eq.symm.trans hd
  have hPinv (g : G) (v : V) (hv : v ∈ P) : ρ g v ∈ P := by
    obtain ⟨x, rfl⟩ := hv
    refine ⟨⟨ρ g x.val, hD g x.val x.property⟩, ?_⟩
    change ρ g x.val + (e ⟨ρ g x.val, _⟩).val = ρ g (x.val + (e x).val)
    rw [hρ, map_add]
  have hD0 : D ≠ ⊥ := by
    intro hh
    rw [hh, finrank_bot] at hd
    contradiction
  obtain ⟨x, hx, hx0⟩ := D.ne_bot_iff.mp hD0
  let a : D := ⟨x, hx⟩
  have ha0 : a ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  have hea0 : (e a).val ≠ 0 := fun h => ha0 (e.injective ((Subtype.ext h).trans (map_zero e).symm))
  have hPD : P ≠ D := by
    intro h
    have hh : a.val + (e a).val ∈ D := by
      have hm : f a ∈ P := ⟨a, rfl⟩
      rw [h] at hm
      exact hm
    have hmem : (e a).val ∈ D := by
      simpa only [add_sub_cancel_left] using D.sub_mem hh a.property
    exact hea0 (hj.le_bot ⟨hmem, (e a).property⟩)
  have hPE : P ≠ E := by
    intro h
    have hh : a.val + (e a).val ∈ E := by
      have hm : f a ∈ P := ⟨a, rfl⟩
      rw [h] at hm
      exact hm
    have hmem : a.val ∈ E := by
      simpa only [add_sub_cancel_right] using E.sub_mem hh (e a).property
    exact hx0 (hj.le_bot ⟨a.property, hmem⟩)
  have hDE : D ≠ E := fun h => hx0 (hj.le_bot ⟨hx, h ▸ hx⟩)
  let g : Bool ⊕ Unit → I :=
    Sum.elim (fun b => if b then ⟨D, hDle, hd, hD⟩ else ⟨E, hEle, he, hE⟩)
      (fun _ => ⟨P, hP, hp, hPinv⟩)
  have hg : Function.Injective g := by
    intro u v huv
    have hh := congrArg Subtype.val huv
    rcases u with u | ⟨⟩ <;> rcases v with v | ⟨⟩
    · cases u <;> cases v <;> simp [g, hDE, Ne.symm hDE] at hh ⊢
    · cases u <;> simp [g, Ne.symm hPE, Ne.symm hPD] at hh
    · cases v <;> simp [g, hPE, hPD] at hh
    · rfl
  have hcard := Nat.card_le_card_of_injective g hg
  rw [Nat.card_sum] at hcard
  exact Nat.lt_of_succ_le (by simpa using hcard)

/-- A coprime two-dimensional action with no scalar characters has
image order dividing the number of projective lines. -/
theorem card_plane_action_range_dvd_prime_add_one {G U : Type*}
    [Group G] [Finite G] [AddCommGroup U] [Finite U]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) U]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (σ : G →* U ≃ₗ[ZMod p] U) (hd : Module.finrank (ZMod p) U = 2) :
    Nat.card σ.range ∣ p + 1 := by
  let F := ZMod p
  let V := Fin 2 → F
  have hdV : Module.finrank F V = 2 := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let e : U ≃ₗ[F] V := LinearEquiv.ofFinrankEq _ _ (hd.trans hdV.symm)
  let a := (LinearMap.GeneralLinearGroup.generalLinearEquiv F U).symm.trans
    ((LinearMap.GeneralLinearGroup.congrLinearEquiv e).trans
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv' (R := F) (n := Fin 2)).toMulEquiv))
  have hcard : Nat.card (U ≃ₗ[F] U) = (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [Nat.card_congr a.toEquiv]
    change Nat.card (Matrix.GeneralLinearGroup (Fin 2) F) = _
    rw [Matrix.card_GL_field, Fin.prod_univ_two]
    simp [F, ZMod.card]
  have hdiv := (Subgroup.card_dvd_of_le (show σ.range ≤ ⊤ from le_top)).trans
    (Subgroup.card_top (G := U ≃ₗ[F] U)).dvd
  have hG := (Subgroup.card_range_dvd σ)
  have hp := (Fact.out : p.Prime).two_le
  have h₁ : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have hh := Nat.sub_add_cancel (by omega : 1 ≤ p)
    have hmul := congrArg (fun n => n * (p + 1)) hh
    rw [Nat.add_mul, one_mul] at hmul
    rw [show p * (p + 1) = p ^ 2 + p by ring] at hmul
    omega
  have h₂ : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub, mul_one, pow_two]
  rw [hcard, h₁, h₂] at hdiv
  have heq : (p - 1) * (p + 1) * (p * (p - 1)) = (p + 1) * (p * (p - 1) ^ 2) := by
    rw [pow_two]
    ac_rfl
  have hdvd : Nat.card σ.range ∣ (p + 1) * (p * (p - 1) ^ 2) := heq ▸ hdiv
  exact ((hc.symm.coprime_dvd_left hG).mul_right ((hu.coprime_dvd_left hG).pow_right 2)).dvd_of_dvd_mul_right hdvd

/-- If the projected group order also avoids the projective line size,
no invariant moving plane exists. -/
theorem not_has_isomorphic_moving_planes_of_coprime_prime_add_one {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype (⊤ : Subgroup G)]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (hplus : (Nat.card G).Coprime (p + 1)) (ρ : G →* V ≃ₗ[ZMod p] V) :
    ¬ HasIsomorphicMovingPlanes ρ := by
  intro h
  obtain ⟨D, E, hD, _, hd, _, _, hs, _⟩ := h
  let σ := restrictLinearAction ρ D hD
  have hr := card_plane_action_range_dvd_prime_add_one hc hu σ hd
  have hcard : Nat.card σ.range = 1 :=
    Nat.dvd_one.mp (hplus.gcd_eq_one ▸ Nat.dvd_gcd (Subgroup.card_range_dvd σ) hr)
  have hσ := MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp hcard)
  have hD0 : D ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hd
    contradiction
  obtain ⟨x, hx, hx0⟩ := D.ne_bot_iff.mp hD0
  have hfix (g : G) : ρ g x = x := by
    have hh := DFunLike.congr_fun (DFunLike.congr_fun hσ g) (⟨x, hx⟩ : D)
    exact congrArg Subtype.val hh
  have hxW : x ∈ (subgroup_average (⊤ : Subgroup G) ρ).ker :=
    hs ▸ ((le_sup_left : D ≤ D ⊔ E) hx)
  have he := subgroup_average_eq_self_of_fixed (⊤ : Subgroup G) ρ
    (top_card_cast_ne_zero_of_coprime hc) x (fun g => hfix g.val)
  exact hx0 (he.symm.trans hxW)

/-- The projective line size gives a sufficient arithmetic condition for the
dimension-four central comparison, including in characteristic three. -/
theorem coprime_restricted_comparison_of_relative_dimension_four_of_coprime_prime_add_one
    {G E V T : Type*} [Group G] [Finite G] [Group E] [Finite E] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P)) (hu : (Nat.card P).Coprime (p - 1))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ x ∈ B.map S.rightHom, t * x = g)
    (hi : ((B.map S.rightHom).subgroupOf P).index = Nat.card T)
    (he : Nat.card {J : Subgroup P // (B.map S.rightHom).subgroupOf P ≤ J} ≤ Nat.card (Subgroup T))
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hplus : (Nat.card P).Coprime (p + 1)) :
    let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  refine coprime_restricted_comparison_of_relative_dimension_four_of_no_isomorphic_moving_planes
    S B P hc hu ht hi he hd (Or.inr ?_)
  intro J _
  dsimp only
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let M := invariantSpan (ρ.comp J.subtype) L
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  have hdiv : Nat.card J ∣ Nat.card P :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := P)).dvd
  exact not_has_isomorphic_moving_planes_of_coprime_prime_add_one (hc.coprime_dvd_right hdiv)
    (hu.coprime_dvd_left hdiv) (hplus.coprime_dvd_left hdiv) (saturatedProjectionAction ρ L J)

end LeftToSolve.MO242299
