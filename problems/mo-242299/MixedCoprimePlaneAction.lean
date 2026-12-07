import MixedCoprimeFourRankComparison
import Mathlib.GroupTheory.Nilpotent

open Module

namespace LeftToSolve.MO242299
universe u

/-- A nonidentity element of a coprime two-dimensional action with no scalar
characters has no eigenline over the coefficient field. -/
theorem plane_action_not_smul_of_ne_one {G U : Type*}
    [Group G] [Finite G] [AddCommGroup U] [Finite U]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) U]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (σ : G →* U ≃ₗ[ZMod p] U) (hd : Module.finrank (ZMod p) U = 2)
    {g : G} (hg : σ g ≠ 1) {v : U} (hv : v ≠ 0) (a : ZMod p) :
    a • v ≠ σ g v := by
  classical
  intro he
  let F := ZMod p
  let H := Subgroup.zpowers g
  let τ := σ.comp H.subtype
  let : Fintype (⊤ : Subgroup H) := Fintype.ofFinite _
  let W := (subgroup_average (⊤ : Subgroup H) τ).ker
  let A := Submodule.span F {v}
  have hdiv : Nat.card H ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show H ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hcH := hc.coprime_dvd_right hdiv
  have huH := hu.coprime_dvd_left hdiv
  have hr := top_card_cast_ne_zero_of_coprime hcH
  have hcomp := isCompl_fixed_averaging_kernel (⊤ : Subgroup H) τ hr
  have hWinv (k : H) (x : U) (hx : x ∈ W) : τ k x ∈ W := by
    change subgroup_average (⊤ : Subgroup H) τ (τ k x) = 0
    rw [← subgroup_average_commutes, show subgroup_average (⊤ : Subgroup H) τ x = 0 from hx, map_zero]
  have hbot : ∀ k, ∀ x ∈ (⊥ : Submodule F U), τ k x ∈ (⊥ : Submodule F U) :=
    fun k x hx => by simpa only [Submodule.mem_bot, map_zero] using congrArg (τ k) hx
  have hWne : W ≠ ⊥ := by
    intro h
    have hh := hcomp.sup_eq_top
    change linear_fixed_submodule (⊤ : Subgroup H) τ ⊔ W = ⊤ at hh
    rw [h, sup_bot_eq] at hh
    apply hg
    apply LinearEquiv.ext
    intro x
    let k : H := ⟨g, Subgroup.mem_zpowers g⟩
    exact (show x ∈ linear_fixed_submodule (⊤ : Subgroup H) τ from
      hh.symm ▸ (Submodule.mem_top : x ∈ ⊤)) k (Subgroup.mem_top k)
  have hgW := finrank_invariant_moving_section_ne_one hcH huH τ ⊥ W bot_le le_rfl hbot hWinv
  change Module.finrank F W - Module.finrank F (⊥ : Submodule F U) ≠ 1 at hgW
  rw [finrank_bot, Nat.sub_zero] at hgW
  have hWtop : W = ⊤ := by
    have hpos : 0 < Module.finrank F W := Nat.pos_of_ne_zero (fun hz => hWne (Submodule.finrank_eq_zero.mp hz))
    have hle : Module.finrank F W ≤ Module.finrank F U := Submodule.finrank_le W
    change Module.finrank F U = 2 at hd
    exact Submodule.eq_top_of_finrank_eq (show Module.finrank F W = Module.finrank F U by omega)
  have hgA (x : U) (hx : x ∈ A) : σ g x ∈ A := by
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, ← he]
    exact A.smul_mem b (A.smul_mem a (Submodule.subset_span (by simp)))
  have hA (k : H) (x : U) (hx : x ∈ A) : τ k x ∈ A := by
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr k.property
    change g ^ n = k.val at hn
    have hall (m : ℕ) : σ (g ^ m) x ∈ A := by
      induction m with
      | zero => simpa using hx
      | succ m ih =>
        rw [pow_succ', map_mul, LinearEquiv.mul_apply]
        exact hgA _ ih
    change σ k.val x ∈ A
    rw [← hn]
    exact hall n
  have hgap := finrank_invariant_moving_section_ne_one hcH huH τ ⊥ A bot_le
    (show A ≤ W by rw [hWtop]; exact le_top) hbot hA
  apply hgap
  change Module.finrank F (F ∙ v) - Module.finrank F (⊥ : Submodule F U) = 1
  rw [finrank_bot, Nat.sub_zero, finrank_span_singleton hv]

private theorem plane_action_isIrreducible_of_nonidentity {G U : Type*}
    [Group G] [Finite G] [AddCommGroup U] [Finite U]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) U]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (σ : G →* U ≃ₗ[ZMod p] U) (hd : Module.finrank (ZMod p) U = 2)
    {g : G} (hg : σ g ≠ 1) (D : Submodule (ZMod p) U)
    (hD : ∀ g, ∀ v ∈ D, σ g v ∈ D) : D = ⊥ ∨ D = ⊤ := by
  by_cases hb : D = ⊥
  · exact Or.inl hb
  right
  by_contra ht
  have hpos := Nat.pos_of_ne_zero (fun hz => hb (Submodule.finrank_eq_zero.mp hz))
  have hle := Submodule.finrank_le D
  have hne : Module.finrank (ZMod p) D ≠ 2 := fun h =>
    ht (Submodule.eq_top_of_finrank_eq (h.trans hd.symm))
  have hdim : Module.finrank (ZMod p) D = 1 := by omega
  obtain ⟨v, hv, hv₀⟩ := D.ne_bot_iff.mp hb
  have hspan : Submodule.span (ZMod p) {v} = D :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
      (by rw [hdim, finrank_span_singleton hv₀])
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ hD g v hv)
  exact plane_action_not_smul_of_ne_one hc hu σ hd hg hv₀ a ha

/-- If a two-dimensional coprime image has a nonidentity central element,
the action is commuting and irreducible, so its image is cyclic. -/
theorem isCyclic_plane_action_range_of_center_ne_bot {G U : Type*}
    [Group G] [Finite G] [AddCommGroup U] [Finite U]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) U]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (σ : G →* U ≃ₗ[ZMod p] U) (hd : Module.finrank (ZMod p) U = 2)
    (hz : Subgroup.center σ.range ≠ ⊥) : IsCyclic σ.range := by
  let F := ZMod p
  let : Nontrivial U := nontrivial_of_finrank_pos (R := F) (by change 0 < Module.finrank (ZMod p) U; omega)
  obtain ⟨z₀, hz₁⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hz
  let z : σ.range := z₀.val
  have hzc : z ∈ Subgroup.center σ.range := z₀.property
  obtain ⟨g, hg⟩ := z.property
  have hg₁ : σ g ≠ 1 := fun hh => hz₁ (Subtype.ext (Subtype.ext (hg.symm.trans hh)))
  have hzc' (t : G) : σ t * σ g = σ g * σ t := by
    have hh := Subgroup.mem_center_iff.mp hzc (σ.rangeRestrict t)
    have h := congrArg Subtype.val hh
    change σ t * z.val = z.val * σ t at h
    rwa [← hg] at h
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  have hi : LinearIndependent F ![v, σ g v] :=
    (LinearIndependent.pair_iff' hv).mpr (plane_action_not_smul_of_ne_one hc hu σ hd hg₁ hv)
  have hb : Submodule.span F ({v, σ g v} : Set U) = ⊤ := by
    have h := hi.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin]; exact hd.symm)
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty] at h
    simpa [Set.pair_comm] using h
  let Z : Module.End F U := (σ g).toLinearMap
  have hform (t : G) : ∃ a b : F, (σ t).toLinearMap = a • (1 : Module.End F U) + b • Z := by
    have hm : σ t v ∈ Submodule.span F ({v, σ g v} : Set U) := hb.symm ▸ Submodule.mem_top
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hm
    refine ⟨a, b, LinearMap.ext_on hb ?_⟩
    intro x hx
    rcases (show x = v ∨ x = σ g v by simpa using hx) with rfl | rfl
    · exact hab.symm
    · change σ t (σ g v) = a • σ g v + b • σ g (σ g v)
      have hh := DFunLike.congr_fun (hzc' t) v
      change σ t (σ g v) = σ g (σ t v) at hh
      rw [hh, ← hab, map_add, map_smul, map_smul]
  apply isCyclic_range_of_commuting_irreducible_action σ ?_
    (plane_action_isIrreducible_of_nonidentity hc hu σ hd hg₁)
  intro x y
  obtain ⟨a, b, hx⟩ := hform x
  obtain ⟨c, d, hy⟩ := hform y
  have hcomm : Commute (a • (1 : Module.End F U) + b • Z) (c • (1 : Module.End F U) + d • Z) := by
    apply Commute.add_left <;> apply Commute.add_right
    · exact ((Commute.refl (1 : Module.End F U)).smul_left a).smul_right c
    · exact (((Commute.one_left Z).smul_left a).smul_right d)
    · exact (((Commute.one_right Z).smul_left b).smul_right c)
    · exact (((Commute.refl Z).smul_left b).smul_right d)
  have hxy : (σ x).toLinearMap * (σ y).toLinearMap =
      (σ y).toLinearMap * (σ x).toLinearMap := by simpa only [hx, hy] using hcomm.eq
  exact LinearEquiv.ext (fun v => DFunLike.congr_fun hxy v)

/-- Nilpotent coprime projected groups act on a plane through a cyclic image. -/
theorem isCyclic_plane_action_range_of_nilpotent {G U : Type*}
    [Group G] [Finite G] [Group.IsNilpotent G] [AddCommGroup U] [Finite U]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) U]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (σ : G →* U ≃ₗ[ZMod p] U) (hd : Module.finrank (ZMod p) U = 2) :
    IsCyclic σ.range := by
  rcases subsingleton_or_nontrivial σ.range with hs | hn
  · let : Subsingleton σ.range := hs
    infer_instance
  let : Nontrivial σ.range := hn
  let : Group.IsNilpotent σ.range := Group.nilpotent_of_surjective σ.rangeRestrict σ.rangeRestrict_surjective
  exact isCyclic_plane_action_range_of_center_ne_bot hc hu σ hd (Group.IsNilpotent.center_ne_bot σ.range)

/-- A full moving space consisting of two equivariantly isomorphic planes
is conjugate to the same plane action on both coordinates. -/
theorem exists_diagonal_plane_action_of_isomorphic_moving_planes {G U : Type*}
    [Group G] [Finite G] [AddCommGroup U] [Finite U]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) U] [Fintype (⊤ : Subgroup G)]
    (ρ : G →* U ≃ₗ[ZMod p] U) (hd : Module.finrank (ZMod p) U = 4)
    (h : HasIsomorphicMovingPlanes ρ) :
    ∃ (D : Submodule (ZMod p) U) (σ : G →* D ≃ₗ[ZMod p] D)
      (e : (D × D) ≃ₗ[ZMod p] U), Module.finrank (ZMod p) D = 2 ∧
      (∀ g x, ρ g (e x) = e (σ g x.1, σ g x.2)) ∧ ρ.ker = σ.ker := by
  let F := ZMod p
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  obtain ⟨D, E, hD, hE, hD₂, hE₂, hdj, hs, a, ha⟩ := h
  have hw : Module.finrank F W = 4 := by
    have hh := Submodule.finrank_sup_add_finrank_inf_eq D E
    rw [disjoint_iff.mp hdj, finrank_bot, add_zero, hD₂, hE₂, hs] at hh
    exact hh
  have hcomp : IsCompl D E := ⟨hdj, codisjoint_iff.mpr (hs.trans
    (Submodule.eq_top_of_finrank_eq (hw.trans hd.symm)))⟩
  let σ := restrictLinearAction ρ D hD
  let e := ((LinearEquiv.refl F D).prodCongr a).trans (D.prodEquivOfIsCompl E hcomp)
  have he (g : G) (x : D × D) : ρ g (e x) = e (σ g x.1, σ g x.2) := by
    change ρ g (x.1.val + (a x.2).val) = (ρ g x.1.val) + (a (σ g x.2)).val
    rw [map_add, show a (σ g x.2) = ⟨ρ g (a x.2).val, hE g _ (a x.2).property⟩ from ha g x.2]
  refine ⟨D, σ, e, hD₂, he, ?_⟩
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro hg
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change ρ g x.val = x.val
    rw [hg]
    rfl
  · intro hg
    apply LinearEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [he, hg]
    rfl

/-- A full isomorphic-plane action of a nilpotent coprime group has cyclic
image of order dividing the number of projective lines in a plane. -/
theorem cyclic_image_of_isomorphic_moving_planes_of_nilpotent {G U : Type*}
    [Group G] [Finite G] [Group.IsNilpotent G] [AddCommGroup U] [Finite U]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) U] [Fintype (⊤ : Subgroup G)]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* U ≃ₗ[ZMod p] U) (hd : Module.finrank (ZMod p) U = 4)
    (h : HasIsomorphicMovingPlanes ρ) :
    IsCyclic ρ.range ∧ Nat.card ρ.range ∣ p + 1 := by
  obtain ⟨D, σ, _, hD, _, hker⟩ := exists_diagonal_plane_action_of_isomorphic_moving_planes ρ hd h
  let e := (QuotientGroup.quotientKerEquivRange ρ).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans (QuotientGroup.quotientKerEquivRange σ))
  let : IsCyclic σ.range := isCyclic_plane_action_range_of_nilpotent hc hu σ hD
  exact ⟨isCyclic_of_injective e.toMonoidHom e.injective,
    (Nat.card_congr e.toEquiv).symm ▸ card_plane_action_range_dvd_prime_add_one hc hu σ hD⟩

/-- A nontrivial cyclic coprime plane action has a scalar model over a field
of cardinality p squared. Evaluation at a nonzero vector identifies the
endomorphism field with the coefficient plane. -/
theorem exists_quadratic_field_scalar_model_of_cyclic_plane_action {G : Type*} {U : Type u}
    [Group G] [Finite G] [AddCommGroup U] [Finite U]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) U]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (σ : G →* U ≃ₗ[ZMod p] U) [IsCyclic σ.range] (hd : Module.finrank (ZMod p) U = 2)
    (hσ : σ ≠ 1) :
    ∃ (K : Type u) (_ : Field K) (χ : G →* Kˣ) (e : K ≃+ U),
      Nat.card K = p ^ 2 ∧ ∀ g u, e ((χ g : K) * u) = σ g (e u) := by
  classical
  let F := ZMod p
  let : Nontrivial U := nontrivial_of_finrank_pos (R := F) (show 0 < Module.finrank F U from hd.symm ▸ (by decide : 0 < 2))
  obtain ⟨g, hg⟩ : ∃ g, σ g ≠ 1 := by
    by_contra! h
    exact hσ (MonoidHom.ext h)
  let π : Representation F G U := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp σ
  let R := MonoidAlgebra F G
  let M := π.asModule
  let K := Module.End R M
  let : Nontrivial M := ‹Nontrivial U›
  let : Finite M := ‹Finite U›
  let : Module F M := π.instModuleAsModule
  let : IsScalarTower F (MonoidAlgebra F G) M := by
    change IsScalarTower F (MonoidAlgebra F G) π.asModule
    infer_instance
  let : IsSimpleModule R M := by
    rw [isSimpleModule_iff]
    refine { eq_bot_or_eq_top := fun T => ?_ }
    let P := Subrepresentation.ofSubmodule' (ρ := π) T
    have hh := plane_action_isIrreducible_of_nonidentity hc hu σ hd hg P.toSubmodule
      (fun t v hv => P.apply_mem_toSubmodule t hv)
    rcases hh with h | h
    · left
      apply bot_unique
      intro v hv
      have hh : v ∈ P.toSubmodule := hv
      rwa [h] at hh
    · right
      apply top_unique
      intro v _
      have ht (w : U) : w ∈ P.toSubmodule := h.symm ▸ (Submodule.mem_top : w ∈ ⊤)
      exact ht (show U from v)
  let : Finite K := Finite.of_injective (fun f : K => (f : M → M)) DFunLike.coe_injective
  let : Field K := littleWedderburn K
  have hcomm (s t : G) : σ s * σ t = σ t * σ s :=
    congrArg Subtype.val (IsMulCommutative.is_comm.comm (σ.rangeRestrict s) (σ.rangeRestrict t))
  let m (f : U →ₗ[F] U) (hf : ∀ t v, f (σ t v) = σ t (f v)) : K :=
    MonoidAlgebra.equivariantOfLinearOfComm (show M →ₗ[F] M from f) (fun t v => by
      rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
      exact hf t v)
  let t : G →* K :=
    { toFun := fun s => m (σ s).toLinearMap (fun t v => DFunLike.congr_fun (hcomm s t) v)
      map_one' := by ext v; change σ 1 v = v; rw [map_one]; rfl
      map_mul' := by intro s t; ext v; change σ (s * t) v = σ s (σ t v); rw [map_mul]; rfl }
  let χ : G →* Kˣ :=
    { toFun := fun x => ⟨t x, t x⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
        by rw [← map_mul, inv_mul_cancel, map_one]⟩
      map_one' := Units.ext (map_one t)
      map_mul' := fun x y => Units.ext (map_mul t x y) }
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  let eval : K →+ U :=
    { toFun := fun k => k (show M from v)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hinj : Function.Injective eval := by
    apply (injective_iff_map_eq_zero eval).mpr
    intro k hk
    by_contra hn
    have h := DFunLike.congr_fun (inv_mul_cancel₀ hn : k⁻¹ * k = 1) (show M from v)
    change k⁻¹ (k (show M from v)) = v at h
    change k (show M from v) = 0 at hk
    rw [hk, map_zero] at h
    exact hv h.symm
  have hsurj : Function.Surjective eval := by
    have hi : LinearIndependent F ![v, σ g v] :=
      (LinearIndependent.pair_iff' hv).mpr (plane_action_not_smul_of_ne_one hc hu σ hd hg hv)
    have hspan : Submodule.span F ({v, σ g v} : Set U) = ⊤ := by
      have h := hi.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin]; exact hd.symm)
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty] at h
      simpa [Set.pair_comm] using h
    intro x
    have hmem : x ∈ Submodule.span F ({v, σ g v} : Set U) := hspan.symm ▸ Submodule.mem_top
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
    let f : U →ₗ[F] U := a • LinearMap.id + b • (σ g).toLinearMap
    have hf (s : G) (w : U) : f (σ s w) = σ s (f w) := by
      change a • σ s w + b • σ g (σ s w) = σ s (a • w + b • σ g w)
      rw [map_add, map_smul, map_smul, show σ g (σ s w) = σ s (σ g w) from DFunLike.congr_fun (hcomm g s) w]
    exact ⟨m f hf, hab⟩
  let e := AddEquiv.ofBijective eval ⟨hinj, hsurj⟩
  refine ⟨K, inferInstance, χ, e, ?_, ?_⟩
  · rw [Nat.card_congr e.toEquiv, Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod, hd]
  · intro s u
    rfl

/-- For nilpotent coprime groups, an isomorphic-plane action is scalar
multiplication on both coordinates over the same quadratic field. The
unit-valued character retains the kernel of the original action. -/
theorem exists_quadratic_diagonal_model_of_nilpotent_action {G : Type*} {U : Type u}
    [Group G] [Finite G] [Group.IsNilpotent G] [AddCommGroup U] [Finite U]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) U] [Fintype (⊤ : Subgroup G)]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* U ≃ₗ[ZMod p] U) (hd : Module.finrank (ZMod p) U = 4)
    (h : HasIsomorphicMovingPlanes ρ) :
    ∃ (K : Type u) (_ : Field K) (χ : G →* Kˣ) (e : (K × K) ≃+ U),
      Nat.card K = p ^ 2 ∧ χ.ker = ρ.ker ∧
      ∀ g u, e ((χ g : K) * u.1, (χ g : K) * u.2) = ρ g (e u) := by
  obtain ⟨D, σ, e, hD, he, hker⟩ := exists_diagonal_plane_action_of_isomorphic_moving_planes ρ hd h
  have hn : σ ≠ 1 := by
    intro hn
    have hr : ρ = 1 := by
      apply MonoidHom.ext
      intro g
      apply MonoidHom.mem_ker.mp
      rw [hker, hn, MonoidHom.mem_ker, MonoidHom.one_apply]
    obtain ⟨A, B, _, _, hA, _, _, hs, _⟩ := h
    have hne : A ≠ ⊥ := by
      intro hb
      rw [hb, finrank_bot] at hA
      contradiction
    obtain ⟨x, hx, hx0⟩ := A.ne_bot_iff.mp hne
    have hxW : x ∈ (subgroup_average (⊤ : Subgroup G) ρ).ker :=
      hs ▸ ((le_sup_left : A ≤ A ⊔ B) hx)
    have hfix := subgroup_average_eq_self_of_fixed (⊤ : Subgroup G) ρ
      (top_card_cast_ne_zero_of_coprime hc) x (fun g => by rw [hr, MonoidHom.one_apply]; rfl)
    exact hx0 (hfix.symm.trans hxW)
  let : IsCyclic σ.range := isCyclic_plane_action_range_of_nilpotent hc hu σ hD
  obtain ⟨K, _, χ, d, hK, hdχ⟩ := exists_quadratic_field_scalar_model_of_cyclic_plane_action hc hu σ hD hn
  let f := (d.prodCongr d).trans e.toAddEquiv
  have hf (g : G) (u : K × K) :
      f ((χ g : K) * u.1, (χ g : K) * u.2) = ρ g (f u) := by
    change e (d ((χ g : K) * u.1), d ((χ g : K) * u.2)) = ρ g (e (d u.1, d u.2))
    rw [hdχ, hdχ, he]
  refine ⟨K, inferInstance, χ, f, hK, ?_, hf⟩
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro hχ
    apply LinearEquiv.ext
    intro x
    obtain ⟨u, rfl⟩ := f.surjective x
    have h := hf g u
    rw [hχ, Units.val_one, one_mul, one_mul] at h
    exact h.symm
  · intro hρ
    apply Units.ext
    have h := hf g (1, 0)
    rw [hρ] at h
    have hχ := congrArg Prod.fst (f.injective h)
    simpa using hχ

/-- A nontrivial restriction of a full isomorphic-plane action has zero
fixed space, even before choosing a field model. -/
theorem fixed_submodule_eq_bot_of_active_isomorphic_moving_planes {G U : Type*}
    [Group G] [Finite G] [AddCommGroup U] [Finite U]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) U] [Fintype (⊤ : Subgroup G)]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* U ≃ₗ[ZMod p] U) (hd : Module.finrank (ZMod p) U = 4)
    (h : HasIsomorphicMovingPlanes ρ) (Y : Subgroup G)
    (hactive : ∃ g ∈ Y, ρ g ≠ 1) :
    linear_fixed_submodule Y ρ = ⊥ := by
  obtain ⟨D, σ, e, hD, he, hker⟩ := exists_diagonal_plane_action_of_isomorphic_moving_planes ρ hd h
  obtain ⟨g, hg, hρ⟩ := hactive
  have hσ : σ g ≠ 1 := fun hh =>
    hρ (MonoidHom.mem_ker.mp (hker.symm ▸ (MonoidHom.mem_ker.mpr hh : g ∈ σ.ker)))
  apply bot_unique
  intro x hx
  obtain ⟨v, rfl⟩ := e.surjective x
  have hv := hx g hg
  rw [he] at hv
  have hv' := e.injective hv
  have hzero (w : D) (hw : σ g w = w) : w = 0 := by
    by_contra hn
    exact (plane_action_not_smul_of_ne_one hc hu σ hD hσ hn 1) (by rwa [one_smul, eq_comm])
  have h₁ := hzero _ (congrArg Prod.fst hv')
  have h₂ := hzero _ (congrArg Prod.snd hv')
  have hz : v = 0 := Prod.ext h₁ h₂
  rw [hz, map_zero]
  exact Submodule.zero_mem _

end LeftToSolve.MO242299
