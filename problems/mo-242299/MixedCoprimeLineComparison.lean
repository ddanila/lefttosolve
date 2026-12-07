import MixedCoprimeComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

universe u

private theorem card_subgroup_dvd {G : Type*} [Group G] (Y : Subgroup G) :
    Nat.card Y ∣ Nat.card G :=
  (Subgroup.card_dvd_of_le (show Y ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd

private theorem subgroup_card_cast_ne_zero_of_coprime {G : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] (hc : p.Coprime (Nat.card G)) (Y : Subgroup G) [Fintype Y] :
    (Fintype.card Y : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  rw [← Nat.card_eq_fintype_card] at hd
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hc) (hd.trans (card_subgroup_dvd Y))

private theorem coprime_relIndex_cast_ne_zero {G : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] (hc : p.Coprime (Nat.card G)) (Y J : Subgroup G) (hYJ : Y ≤ J) :
    (Y.relIndex J : ZMod p) ≠ 0 := by
  intro hz
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hc)
    (((ZMod.natCast_eq_zero_iff _ _).mp hz).trans
      ((Subgroup.relIndex_dvd_index_of_le hYJ).trans Y.index_dvd_card))

set_option maxHeartbeats 1500000 in
/-- A scalar line moved by a bottom element contributes at most two choices to each overgroup of the complementary interval. -/
theorem coprime_split_interval_card_le_twice_fixed_part
    {G V U : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    [AddCommGroup U] [Finite U] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] [Module (ZMod p) U]
    (hc : p.Coprime (Nat.card G)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (U × ZMod p))
    (σ : G →* U ≃ₗ[ZMod p] U) (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (y : Y) (hy : σ y.val = 1) (hχ : χ y.val ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let E' := Multiplicative U ⋊[linearActionMulAut σ] G
    let B' := splitCoordinateSubgroup Y σ ⊥ (fun _ _ _ hv => by rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero])
    Nat.card {K : Subgroup E // B ≤ K} ≤ 2 * Nat.card {K : Subgroup E' // B' ≤ K} := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let E' := Multiplicative U ⋊[linearActionMulAut σ] G
  let h0 : ∀ g ∈ Y, ∀ v ∈ (⊥ : Submodule F U), σ g v ∈ (⊥ : Submodule F U) := by
    intro g _ v hv
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  let B0 := splitCoordinateSubgroup Y σ ⊥ h0
  let B1 := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite E' := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype {K : Subgroup E // B1 ≤ K} := Fintype.ofFinite _
  let : Fintype {K : Subgroup E' // B0 ≤ K} := Fintype.ofFinite _
  let T := SplitIntervalCoordinates Y ρ L
  let T' := SplitIntervalCoordinates Y σ (⊥ : Submodule F U)
  let : Fintype T := Fintype.ofFinite _
  let : Fintype T' := Fintype.ofFinite _
  let f := e.toLinearMap.comp L.mkQ
  let g := (LinearMap.fst F U F).comp f
  have hf : Function.Surjective f := e.surjective.comp L.mkQ_surjective
  have hg : Function.Surjective g := fun u => by
    obtain ⟨x, hx⟩ := hf (u, 0)
    exact ⟨x, congrArg Prod.fst hx⟩
  have hker : f.ker = L := by
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  have he' (j : G) (x : V) :
      f (ρ j x) = (σ j (f x).1, (χ j : F) * (f x).2) := by
    simpa only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, quotientModuleAction_mkQ] using he j (L.mkQ x)
  let W (z : T) := z.val.2.map f
  let S (z : T) := z.val.2.map g
  let B (z : T) := (W z).comap (LinearMap.inr F U F)
  have hc' : (χ y.val : F) ≠ 1 := fun h => hχ (Units.ext h)
  have hW (z : T) : W z = ((W z).comap (LinearMap.inl F U F)).prod (B z) := by
    apply submodule_eq_prod_of_invariant_distinct_block_scalars
      (c := (1 : F)) (d := (χ y.val : F)) _ hc'.symm
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    refine Submodule.mem_map.mpr ⟨ρ y.val x, z.property.2.2 y.val (z.property.1 y.property) x hx, ?_⟩
    rw [he', hy, one_smul]
    rfl
  have hWS (z : T) : W z = (S z).prod (B z) := by
    have hh : S z = (W z).comap (LinearMap.inl F U F) := by
      apply le_antisymm
      · intro u hu
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
        have hxW : f x ∈ W z := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
        rw [hW z] at hxW
        exact hxW.1
      · intro u hu
        obtain ⟨x, hx, heq⟩ := Submodule.mem_map.mp (show (u, 0) ∈ W z from hu)
        exact Submodule.mem_map.mpr ⟨x, hx, congrArg Prod.fst heq⟩
    rw [hh]
    exact hW z
  have hB (z : T) : B z = ⊥ ∨ B z = ⊤ := by
    by_cases h : B z = ⊥
    · exact Or.inl h
    · right
      obtain ⟨b, hb, hb₀⟩ := (B z).ne_bot_iff.mp h
      apply top_unique
      intro x _
      simpa only [smul_eq_mul, div_mul_cancel₀ _ hb₀] using (B z).smul_mem (x / b) hb
  let toPlane (z : T) : T' :=
    ⟨(z.val.1, S z), z.property.1, bot_le, fun j hj u hu => by
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
      exact Submodule.mem_map.mpr ⟨ρ j x, z.property.2.2 j hj x hx, congrArg Prod.fst (he' j x)⟩⟩
  let t (z : T) := (toPlane z, decide (B z = ⊤))
  have ht : Function.Injective t := by
    intro x z hh
    have hS : S x = S z := congrArg (fun w : T' × Bool => w.1.val.2) hh
    have hB' : B x = B z := by
      have htop : B x = ⊤ ↔ B z = ⊤ := decide_eq_decide.mp (congrArg Prod.snd hh)
      by_cases hx : B x = ⊤
      · exact hx.trans (htop.mp hx).symm
      · exact ((hB x).resolve_right hx).trans ((hB z).resolve_right (hx ∘ htop.mpr)).symm
    have hcomap (z : T) : (W z).comap f = z.val.2 := by
      rw [Submodule.comap_map_eq, hker, sup_eq_left.mpr z.property.2.1]
    have hW' : W x = W z := by rw [hWS x, hWS z, hS, hB']
    apply Subtype.ext
    have hJ : x.val.1 = z.val.1 := congrArg (fun w : T' × Bool => w.1.val.1) hh
    apply Prod.ext hJ
    rw [← hcomap x, ← hcomap z, hW']
  have hm (z : T) :
      splitCoordinateMultiplicity Y ρ L z = splitCoordinateMultiplicity Y σ ⊥ (toPlane z) := by
    let J := z.val.1
    let D := z.val.2
    let P := Y.subgroupOf J
    let α := quotientModuleAction (ρ.comp J.subtype) D (fun j => z.property.2.2 j.val j.property)
    let β := quotientModuleAction (σ.comp J.subtype) (S z) (fun j => (toPlane z).property.2.2 j.val j.property)
    let m := D.mapQ (S z) g (fun x hx => Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    let : Fintype P := Fintype.ofFinite _
    let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
    let : Finite (U ⧸ S z) := Finite.of_surjective (S z).mkQ (S z).mkQ_surjective
    have hms : Function.Surjective m := by
      intro w
      obtain ⟨u, rfl⟩ := (S z).mkQ_surjective w
      obtain ⟨x, rfl⟩ := hg u
      exact ⟨D.mkQ x, rfl⟩
    have hme (j : J) (v : V ⧸ D) : m (α j v) = β j (m v) := by
      obtain ⟨x, rfl⟩ := D.mkQ_surjective v
      change (S z).mkQ (g (ρ j.val x)) = (S z).mkQ (σ j.val (g x))
      exact congrArg (S z).mkQ (congrArg Prod.fst (he' j.val x))
    have hmk (v : V ⧸ D) (hv : v ∈ linear_fixed_submodule P α) (hmv : m v = 0) : v = 0 := by
      obtain ⟨x, rfl⟩ := D.mkQ_surjective v
      have hx₁ : (f x).1 ∈ S z := (Submodule.Quotient.mk_eq_zero _).mp hmv
      have heq := hv ⟨y.val, z.property.1 y.property⟩ y.property
      change D.mkQ (ρ y.val x) = D.mkQ x at heq
      have hxD : ρ y.val x - x ∈ D := (Submodule.Quotient.mk_eq_zero _).mp (by change D.mkQ _ = 0; rw [map_sub, heq, sub_self])
      have hh : f (ρ y.val x - x) ∈ W z := Submodule.mem_map.mpr ⟨_, hxD, rfl⟩
      rw [map_sub, he', hy, hWS z] at hh
      have hx₂ : ((χ y.val : F) - 1) * (f x).2 ∈ B z := by
        rw [sub_mul, one_mul]
        exact hh.2
      have hx₂' := (B z).smul_mem (((χ y.val : F) - 1)⁻¹) hx₂
      rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hc'), one_mul] at hx₂'
      have hmem : f x ∈ W z := hWS z ▸ ⟨hx₁, hx₂'⟩
      change x ∈ (W z).comap f at hmem
      rw [Submodule.comap_map_eq, hker, sup_eq_left.mpr z.property.2.1] at hmem
      exact (Submodule.Quotient.mk_eq_zero _).mpr hmem
    exact relative_fixed_quotient_card_eq_of_equivariant_surjective_of_injective_on_fixed P
      (subgroup_card_cast_ne_zero_of_coprime (hc.coprime_dvd_right (card_subgroup_dvd J)) P)
      (subgroup_card_cast_ne_zero_of_coprime (hc.coprime_dvd_right (card_subgroup_dvd J)) ⊤) α β m hms hme hmk
      (by rw [Nat.card_eq_fintype_card (α := F), ZMod.card])
  have hs₁ := splitInterval_weighted_sum Y ρ L (fun g _ => hL g)
    (coprime_relIndex_cast_ne_zero hc Y) (fun _ => 1)
  have hs₂ := splitInterval_weighted_sum Y σ ⊥ h0
    (coprime_relIndex_cast_ne_zero hc Y) (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one, ← Nat.card_eq_fintype_card, Nat.cast_id] at hs₁ hs₂
  change Nat.card {K : Subgroup E // B1 ≤ K} ≤ 2 * Nat.card {K : Subgroup E' // B0 ≤ K}
  rw [hs₁, hs₂]
  let w (z : T' × Bool) := splitCoordinateMultiplicity Y σ ⊥ z.1
  calc
    _ = ∑ z : T, w (t z) := Finset.sum_congr rfl (fun z _ => hm z)
    _ = ∑ z ∈ Finset.univ.image t, w z := by rw [Finset.sum_image ht.injOn]
    _ ≤ ∑ z : T' × Bool, w z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
      simp [w]
      rfl

set_option maxHeartbeats 1500000 in
/-- Adjoin a central line to pay for a scalar line moved by the bottom. -/
theorem split_coprime_comparison_of_bottom_line_scalar
    {G V U : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    [AddCommGroup U] [Finite U] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] [Module (ZMod p) U]
    (hc : p.Coprime (Nat.card G)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (U × ZMod p))
    (σ : G →* U ≃ₗ[ZMod p] U) (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (hcomparison :
      let E' := Multiplicative U ⋊[linearActionMulAut σ] G
      let B' := splitCoordinateSubgroup Y σ ⊥ (fun g _ v hv => by
        rw [Submodule.mem_bot] at hv ⊢
        rw [hv, map_zero])
      ∃ (D : Type u) (_ : Group D), Nat.card D = B'.index ∧
        Nat.card {K : Subgroup E' // B' ≤ K} ≤ Nat.card (Subgroup D))
    (y : Y) (hy : σ y.val = 1) (hχ : χ y.val ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let E' := Multiplicative U ⋊[linearActionMulAut σ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let h0 : ∀ g, ∀ v ∈ (⊥ : Submodule F U), σ g v ∈ (⊥ : Submodule F U) := by
    intro g v hv
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  let B' := splitCoordinateSubgroup Y σ ⊥ (fun g _ => h0 g)
  let r := Module.finrank F U
  obtain ⟨D, _, hD, hcount⟩ := hcomparison
  let W := Multiplicative F
  have hidx' : B'.index = p ^ r * Y.index := by
    have htop : splitKernelIntersection σ (⊤ : Subgroup E') = ⊤ := by
      ext x
      simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
    rw [← Subgroup.relIndex_top_right, splitSubgroup_relIndex σ B' ⊤ le_top,
      splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
      Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
      Subgroup.relIndex_top_right, htop, finrank_top, finrank_bot, Nat.sub_zero]
  have hidx : B.index = p ^ (r + 1) * Y.index := by
    have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
      ext x
      simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
    have hd : Module.finrank F (V ⧸ L) = r + 1 := by
      rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
    have hdim := L.finrank_quotient_add_finrank
    change Module.finrank F (V ⧸ L) + Module.finrank F L = Module.finrank F V at hdim
    rw [hd] at hdim
    rw [← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
      splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
      Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
      Subgroup.relIndex_top_right, htop, finrank_top,
      show Module.finrank F V - Module.finrank F L = r + 1 by omega]
  have hD' : Nat.card D = p ^ r * Y.index := hD.trans hidx'
  let : Finite E' := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite D := Nat.finite_of_card_ne_zero (hD.symm ▸ B'.index_ne_zero_of_finite)
  have hw : Nat.card W = p := by
    change Nat.card F = p
    rw [Nat.card_eq_fintype_card, ZMod.card]
  let k (b : Bool) : Subgroup W := if b then ⊤ else ⊥
  let j (z : Subgroup D × Bool) : Subgroup (D × W) := z.1.prod (k z.2)
  have hj : Function.Injective j := by
    intro x z hh
    have h₁ : x.1 = z.1 := by
      ext d
      have h := SetLike.ext_iff.mp hh (d, 1)
      simpa only [j, Subgroup.mem_prod, Subgroup.one_mem, and_true] using h
    have h₂ : k x.2 = k z.2 := by
      ext w
      have h := SetLike.ext_iff.mp hh (1, w)
      simpa only [j, Subgroup.mem_prod, Subgroup.one_mem, true_and] using h
    refine Prod.ext h₁ ?_
    have hne : (⊥ : Subgroup W) ≠ ⊤ := bot_ne_top
    cases hx : x.2 <;> cases hz : z.2
    · rfl
    · exact (hne (by simpa only [k, hx, hz, Bool.false_eq_true, if_false, if_true] using h₂)).elim
    · exact (hne (by simpa only [k, hx, hz, Bool.false_eq_true, if_false, if_true] using h₂.symm)).elim
    · rfl
  refine ⟨D × W, inferInstance, ?_, ?_⟩
  · rw [Nat.card_prod, hD', hw, hidx]
    rw [pow_succ]
    ring
  · have hprod := Nat.card_le_card_of_injective j hj
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.mul_comm] at hprod
    exact (coprime_split_interval_card_le_twice_fixed_part hc Y ρ L hL e σ χ he y hy hχ).trans
      ((Nat.mul_le_mul_left 2 hcount).trans hprod)

/-- A module for a group of order prime to the characteristic has invariant complements. -/
theorem exists_invariant_complement_of_coprime_card {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G))
    (ρ : G →* V ≃ₗ[ZMod p] V) (U : Submodule (ZMod p) V)
    (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U) :
    ∃ W : Submodule (ZMod p) V, IsCompl U W ∧ ∀ g, ∀ v ∈ W, ρ g v ∈ W := by
  let F := ZMod p
  let π : Representation F G V := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ
  let P : Subrepresentation π := ⟨U, fun g _ hv => hU g _ hv⟩
  let : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  have hr := subgroup_card_cast_ne_zero_of_coprime hc (⊤ : Subgroup G)
  have he : Nat.card (⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [← Nat.card_eq_fintype_card, he] at hr
  let : NeZero (Nat.card G : F) := ⟨hr⟩
  obtain ⟨W, hW⟩ := MonoidAlgebra.Submodule.exists_isCompl P.asSubmodule
  let W' := Subrepresentation.ofSubmodule' W
  have hh : IsCompl P W' :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := π)).symm.isCompl hW
  refine ⟨W'.toSubmodule, ?_, fun g _ hv => W'.apply_mem_toSubmodule g hv⟩
  exact ⟨by
    rw [disjoint_iff_inf_le]
    exact (disjoint_iff_inf_le.mp hh.disjoint : P ⊓ W' ≤ ⊥),
    by
    rw [codisjoint_iff_le_sup]
    exact (codisjoint_iff_le_sup.mp hh.codisjoint : ⊤ ≤ P ⊔ W')⟩

/-- Over a coprime projection, the bottom fixed space is invariant exactly when its averaging kernel is invariant. -/
theorem coprime_projection_preserves_fixed_iff_preserves_moving {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y J : Subgroup G) [Fintype Y]
    (hYJ : Y ≤ J) (ρ : G →* V ≃ₗ[ZMod p] V) :
    let A := linear_fixed_submodule Y ρ
    let W := (subgroup_average Y ρ).ker
    (∀ g ∈ J, ∀ v ∈ A, ρ g v ∈ A) ↔ (∀ g ∈ J, ∀ v ∈ W, ρ g v ∈ W) := by
  let F := ZMod p
  let A := linear_fixed_submodule Y ρ
  let W := (subgroup_average Y ρ).ker
  let σ := ρ.comp J.subtype
  have hr := subgroup_card_cast_ne_zero_of_coprime hc Y
  have hAW := isCompl_fixed_averaging_kernel Y ρ hr
  have hdim := Submodule.finrank_add_eq_of_isCompl hAW
  change Module.finrank F A + Module.finrank F W = Module.finrank F V at hdim
  have hsplit (C : Submodule F V) (hC : ∀ g, ∀ v ∈ C, σ g v ∈ C) :
      C = (C ⊓ A) ⊔ (C ⊓ W) := by
    have hh := (invariant_submodule_eq_fixed_sup_moving Y ρ hr C
      (fun g hg => hC ⟨g, hYJ hg⟩)).1
    rwa [subgroup_average_range Y ρ hr] at hh
  change (∀ g ∈ J, ∀ v ∈ A, ρ g v ∈ A) ↔ (∀ g ∈ J, ∀ v ∈ W, ρ g v ∈ W)
  constructor
  · intro hA
    obtain ⟨C, hC, hCinv⟩ := exists_invariant_complement_of_coprime_card
      (hc.coprime_dvd_right (card_subgroup_dvd J)) σ A (fun g => hA g.val g.property)
    have hdimC := Submodule.finrank_add_eq_of_isCompl hC
    change Module.finrank F A + Module.finrank F C = Module.finrank F V at hdimC
    have hCA : C ⊓ A = ⊥ := hC.disjoint.symm.eq_bot
    have hCW : C ≤ W := by
      conv_lhs => rw [hsplit C hCinv, hCA, bot_sup_eq]
      exact inf_le_right
    have he : C = W := Submodule.eq_of_le_of_finrank_le hCW (show Module.finrank F W ≤ Module.finrank F C by omega)
    exact fun g hg => he ▸ hCinv ⟨g, hg⟩
  · intro hW
    obtain ⟨C, hC, hCinv⟩ := exists_invariant_complement_of_coprime_card
      (hc.coprime_dvd_right (card_subgroup_dvd J)) σ W (fun g => hW g.val g.property)
    have hdimC := Submodule.finrank_add_eq_of_isCompl hC
    change Module.finrank F W + Module.finrank F C = Module.finrank F V at hdimC
    have hCW : C ⊓ W = ⊥ := hC.disjoint.symm.eq_bot
    have hCA : C ≤ A := by
      conv_lhs => rw [hsplit C hCinv, hCW, sup_bot_eq]
      exact inf_le_right
    have he : C = A := Submodule.eq_of_le_of_finrank_le hCA (show Module.finrank F A ≤ Module.finrank F C by omega)
    exact fun g hg => he ▸ hCinv ⟨g, hg⟩

set_option maxHeartbeats 1500000 in
/-- Reduce an invariant bottom moving line to a smaller module with trivial bottom action. -/
theorem split_coprime_comparison_of_invariant_bottom_moving_line
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hw :
      let _ : Fintype Y := Fintype.ofFinite Y
      Module.finrank (ZMod p) (subgroup_average Y (quotientModuleAction ρ L hL)).ker = 1)
    (hA : ∀ g, ∀ v ∈ linear_fixed_submodule Y (quotientModuleAction ρ L hL),
      quotientModuleAction ρ L hL g v ∈ linear_fixed_submodule Y (quotientModuleAction ρ L hL))
    (htrivial : ∀ (U : Type u) [AddCommGroup U] [Finite U] [Module (ZMod p) U]
      (σ : G →* U ≃ₗ[ZMod p] U),
      Module.finrank (ZMod p) U < Module.finrank (ZMod p) (V ⧸ L) →
      σ.comp Y.subtype = 1 →
      let E' := Multiplicative U ⋊[linearActionMulAut σ] G
      let B' := splitCoordinateSubgroup Y σ ⊥ (fun g _ v hv => by
        rw [Submodule.mem_bot] at hv ⊢
        rw [hv, map_zero])
      ∃ (D : Type u) (_ : Group D), Nat.card D = B'.index ∧
        Nat.card {K : Subgroup E' // B' ≤ K} ≤ Nat.card (Subgroup D)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Y := Fintype.ofFinite _
  let W := (subgroup_average Y β).ker
  have hW (g : G) : ∀ v ∈ W, β g v ∈ W :=
    (coprime_projection_preserves_fixed_iff_preserves_moving hc Y ⊤ le_top β).mp
      (fun j _ => hA j) g (Subgroup.mem_top g)
  have hr := subgroup_card_cast_ne_zero_of_coprime hc Y
  have hAW := isCompl_fixed_averaging_kernel Y β hr
  have hdim := Submodule.finrank_add_eq_of_isCompl hAW
  change Module.finrank F A + Module.finrank F W = Module.finrank F Q at hdim
  change Module.finrank F W = 1 at hw
  let eW : W ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (hw.trans (Module.finrank_self F).symm)
  obtain ⟨χ, hχ⟩ := exists_scalar_character_of_invariant_line β W hW eW
  let σ := restrictLinearAction β A hA
  let c := A.prodEquivOfIsCompl W hAW
  let e := c.symm.trans ((LinearEquiv.refl F A).prodCongr eW)
  have he (g : G) (v : Q) : e (β g v) = (σ g (e v).1, (χ g : F) * (e v).2) := by
    obtain ⟨⟨u, w⟩, rfl⟩ := c.surjective v
    let z : A × W := (⟨β g u, hA g u u.property⟩, ⟨β g w, hW g w w.property⟩)
    have hz : β g (c (u, w)) = c z := by
      change β g ((u : Q) + w) = β g u + β g w
      rw [map_add]
    rw [hz]
    change ((c.symm (c z)).1, eW (c.symm (c z)).2) =
      (σ g (c.symm (c (u, w))).1, (χ g : F) * eW (c.symm (c (u, w))).2)
    rw [c.symm_apply_apply, c.symm_apply_apply]
    exact Prod.ext rfl (hχ g w)
  have hy : ∃ y : Y, χ y.val ≠ 1 := by
    by_contra hn
    push Not at hn
    have hWA : W ≤ A := by
      intro w hw' g hg
      have hh := hχ g ⟨w, hw'⟩
      rw [hn ⟨g, hg⟩, Units.val_one, one_mul] at hh
      exact congrArg Subtype.val (eW.injective hh)
    have hz : W = ⊥ := le_antisymm (hAW.disjoint hWA le_rfl) bot_le
    rw [hz, finrank_bot] at hw
    contradiction
  obtain ⟨y, hy⟩ := hy
  have hσ : σ y.val = 1 := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change β y.val v.val = v.val
    exact v.property y.val y.property
  have hσY : σ.comp Y.subtype = 1 := by
    apply MonoidHom.ext
    intro g
    apply LinearEquiv.ext
    intro v
    exact Subtype.ext (v.property g.val g.property)
  have hdlt : Module.finrank F A < Module.finrank F Q := by omega
  exact split_coprime_comparison_of_bottom_line_scalar
    hc Y ρ L hL e σ χ he (htrivial A σ hdlt hσY) y hσ hy

/-- Both projected factors may act if one acts only on a scalar line
that some bottom element moves while fixing the complementary module. -/
theorem split_coprime_two_factor_comparison_of_bottom_line_scalar
    {U T V W : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] [AddCommGroup W] [Finite W]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] [Module (ZMod p) W]
    (hc : p.Coprime (Nat.card (U × T))) (hpq : p.Coprime q)
    (hpr : p.Coprime r) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (W × ZMod p))
    (σ : U →* W ≃ₗ[ZMod p] W) (χ : U × T →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g.1 (e v).1, (χ g : ZMod p) * (e v).2))
    (y : X.prod Z) (hy : σ y.val.1 = 1) (hχ : χ y.val ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun g _ => hL g)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  apply split_coprime_comparison_of_bottom_line_scalar hc (X.prod Z) ρ L hL e
    (σ.comp (MonoidHom.fst U T)) χ he _ y hy hχ
  exact split_coprime_two_factor_projected_comparison hpq hpr hqr X Z hi hj σ ⊥
    (fun _ _ _ hv => by rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero])

end LeftToSolve.MO242299
