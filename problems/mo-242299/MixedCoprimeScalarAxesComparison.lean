import MixedCoprimeScalarBottomComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

/-- An interval over a product bottom of coprime indices splits into
the two factor intervals. -/
noncomputable def coprime_product_interval_equiv {G T : Type*} [Group G] [Group T]
    (X : Subgroup G) (Z : Subgroup T) (hc : X.index.Coprime Z.index) :
    {J : Subgroup G // X ≤ J} × {J : Subgroup T // Z ≤ J} ≃
      {J : Subgroup (G × T) // X.prod Z ≤ J} := by
  let f (z : {J : Subgroup G // X ≤ J} × {J : Subgroup T // Z ≤ J}) :
      {J : Subgroup (G × T) // X.prod Z ≤ J} :=
    ⟨z.1.val.prod z.2.val, fun _ hz => ⟨z.1.property hz.1, z.2.property hz.2⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    have hh := congrArg Subtype.val he
    apply Prod.ext
    · apply Subtype.ext
      ext g
      simpa only [f, Subgroup.mem_prod, Subgroup.one_mem, and_true] using
        SetLike.ext_iff.mp hh (g, (1 : T))
    · apply Subtype.ext
      ext t
      simpa only [f, Subgroup.mem_prod, Subgroup.one_mem, true_and] using
        SetLike.ext_iff.mp hh ((1 : G), t)
  · intro J
    obtain ⟨U, W, hU, hW, hJ⟩ := coprime_product_overgroup X Z hc J.property
    exact ⟨(⟨U, hU⟩, ⟨W, hW⟩), Subtype.ext hJ.symm⟩

private theorem coprime_product_interval_equiv_val {G T : Type*} [Group G] [Group T]
    (X : Subgroup G) (Z : Subgroup T) (hc : X.index.Coprime Z.index)
    (z : {J : Subgroup G // X ≤ J} × {J : Subgroup T // Z ≤ J}) :
    (coprime_product_interval_equiv X Z hc z).val = z.1.val.prod z.2.val := rfl

private theorem coprod_character_trivial_iff {A B C : Type*}
    [Group A] [Group B] [CommGroup C] (f : A →* C) (g : B →* C)
    (X : Subgroup A) (Z : Subgroup B) :
    (f.coprod g).comp (X.prod Z).subtype = 1 ↔ f.comp X.subtype = 1 ∧ g.comp Z.subtype = 1 := by
  constructor
  · intro h
    constructor
    · apply MonoidHom.ext
      intro x
      have hh := DFunLike.congr_fun h (⟨(x.val, 1), ⟨x.property, Z.one_mem⟩⟩ : X.prod Z)
      change f x.val * g 1 = 1 at hh
      simpa only [map_one, mul_one, MonoidHom.comp_apply, Subgroup.subtype_apply,
        MonoidHom.one_apply] using hh
    · apply MonoidHom.ext
      intro z
      have hh := DFunLike.congr_fun h (⟨(1, z.val), ⟨X.one_mem, z.property⟩⟩ : X.prod Z)
      change f 1 * g z.val = 1 at hh
      simpa only [map_one, one_mul, MonoidHom.comp_apply, Subgroup.subtype_apply,
        MonoidHom.one_apply] using hh
  · rintro ⟨h₁, h₂⟩
    apply MonoidHom.ext
    intro x
    have h₁' : f x.val.1 = 1 := DFunLike.congr_fun h₁ (⟨x.val.1, x.property.1⟩ : X)
    have h₂' : g x.val.2 = 1 := DFunLike.congr_fun h₂ (⟨x.val.2, x.property.2⟩ : Z)
    change f x.val.1 * g x.val.2 = 1
    rw [h₁', h₂', one_mul]

/-- Every cyclic mark on a prime-power interval with trivial bottom
can be carried into the elementary model by a final-coordinate mark. -/
theorem prime_power_interval_embedding_preserves_cyclic_mark
    {G C : Type*} [Group G] [Finite G] [Group C] [IsCyclic C] {q a : ℕ} [Fact q.Prime]
    (hG : IsPGroup q G) (Y : Subgroup G) (hi : Y.index = q ^ (a + 1))
    (χ : G →* C) (hY : χ.comp Y.subtype = 1)
    {D : Type*} [Group D] (ψ : Multiplicative (ZMod q) →* D) (hψ : χ ≠ 1 → Function.Injective ψ) :
    let T := Multiplicative ((Fin a → ZMod q) × ZMod q)
    let pr : T →* Multiplicative (ZMod q) :=
      { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
        map_one' := rfl, map_mul' := fun _ _ => rfl }
    ∃ (e : {J : Subgroup G // Y ≤ J} ↪ Subgroup T),
      ∀ J, χ.comp J.val.subtype ≠ 1 → (ψ.comp pr).comp (e J).subtype ≠ 1 := by
  let F := ZMod q
  let V := (Fin a → F) × F
  let T := Multiplicative V
  let pr : T →* Multiplicative F :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  by_cases hχ : χ = 1
  · obtain ⟨i, _⟩ := prime_power_interval_rank_embedding Y hi
    let j : (Fin (a + 1) → F) ≃ₗ[F] V := LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Fintype.card_fin, Module.finrank_self])
    exact ⟨i.trans j.toAddEquiv.toMultiplicative.mapSubgroup.toEquiv.toEmbedding,
      fun _ h => (h (by rw [hχ]; rfl)).elim⟩
  let χr := χ.rangeRestrict
  let : Nontrivial χ.range := by
    by_contra! h
    apply hχ
    apply MonoidHom.ext
    intro g
    exact congrArg Subtype.val (Subsingleton.elim (χr g) 1)
  have hk (J : Subgroup G) : J ≤ χr.ker ↔ χ.comp J.subtype = 1 := by
    constructor
    · intro h
      exact MonoidHom.ext fun g => congrArg Subtype.val (MonoidHom.mem_ker.mp (h g.property))
    · intro h g hg
      exact MonoidHom.mem_ker.mpr (Subtype.ext (DFunLike.congr_fun h (⟨g, hg⟩ : J)))
  obtain ⟨i, hiMark⟩ := cyclic_character_projection_embedding hG χr
    χ.rangeRestrict_surjective Y ((hk Y).mpr hY) hi
  let c : Submodule F V ≃ Subgroup T :=
    (AddSubgroup.toZModSubmodule q).symm.toEquiv.trans AddSubgroup.toSubgroup.toEquiv
  let e := i.trans c.toEmbedding
  refine ⟨e, fun J hJ h => ?_⟩
  apply hJ
  apply (hk _).mp
  apply (hiMark J).2.mp
  intro x hx
  have hx' : Multiplicative.ofAdd x ∈ e J := hx
  have he := DFunLike.congr_fun h (⟨Multiplicative.ofAdd x, hx'⟩ : e J)
  change ψ (Multiplicative.ofAdd x.2) = 1 at he
  exact LinearMap.mem_ker.mpr (show x.2 = 0 from hψ hχ (he.trans (map_one ψ).symm))

private theorem exists_model_scalar_mark {G : Type*} [Group G]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hG : IsPGroup q G) (χ : G →* (ZMod p)ˣ) :
    ∃ ψ : Multiplicative (ZMod q) →* (ZMod p)ˣ, χ ≠ 1 → Function.Injective ψ := by
  by_cases h : q ∣ p - 1
  · have hh : q ∣ Nat.card (ZMod p) - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card]; exact h
    obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hh
    exact ⟨ψ, fun _ => hψ⟩
  · have hχ : χ = 1 := by
      apply MonoidHom.ext
      intro g
      have h₁ := orderOf_map_dvd χ g
      have h₂ : orderOf (χ g) ∣ p - 1 := by
        have hh := orderOf_dvd_natCard (χ g)
        rwa [Nat.card_eq_fintype_card, ZMod.card_units] at hh
      have hg := hG.orderOf_coprime ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr h) g
      exact orderOf_eq_one_iff.mp
        (Nat.dvd_one.mp (hg.gcd_eq_one ▸ Nat.dvd_gcd h₁ h₂))
    exact ⟨1, fun h => (h hχ).elim⟩

set_option maxHeartbeats 1500000 in
/-- A projected embedding that carries active scalar marks into active
model marks lifts to a comparison of the full subgroup interval. -/
theorem split_coprime_comparison_of_marked_projection_embedding
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L)
    (χ : G →* (ZMod p)ˣ)
    (hχ : ∀ J : Subgroup G, χ.comp J.subtype = 1 → saturatedProjectionAction ρ L J = 1)
    (γ : T →* (ZMod p)ˣ) (hi : Nat.card T = Y.index)
    (e : {J : Subgroup G // Y ≤ J} ↪ Subgroup T)
    (he : ∀ J, χ.comp J.val.subtype ≠ 1 → γ.comp (e J).subtype ≠ 1) :
    let F := ZMod p
    let Q := V ⧸ L
    let D := Multiplicative Q ⋊[linearActionMulAut ((extensionFieldUnitAction F F Q).comp γ)] T
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let D := Multiplicative Q ⋊[linearActionMulAut ((extensionFieldUnitAction F F Q).comp γ)] T
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let I := {J : Subgroup G // Y ≤ J}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  let C := Nat.card (Submodule F Q)
  let R := ∑ W : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F W)
  have hrs : C ≤ R := by
    change Nat.card (Submodule F Q) ≤ _
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _ : Submodule F Q, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  have hs : Nat.card {K : Subgroup E // B ≤ K} ≤ C * Nat.card I +
      (R - C) * Nat.card {J : I // χ.comp J.val.subtype ≠ 1} := by
    apply split_interval_card_le_of_marked_projection_bounds Y ρ L hL (fun J => χ.comp J.subtype ≠ 1)
    intro J
    dsimp only
    by_cases h : χ.comp J.subtype = 1
    · rw [if_neg (not_not.mpr h), add_zero]
      let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
      rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L hL
        (coprime_relative_index_cast_ne_zero hc Y) J]
      exact split_inactive_projection_coordinate_sum_le Y ρ L J (hχ J h)
    · rw [if_pos h, Nat.add_sub_of_le hrs]
      exact coprime_projection_fiber_le_codimension_weights hc Y ρ L hL J
  let g (J : {J : I // χ.comp J.val.subtype ≠ 1}) : {K : Subgroup T // γ.comp K.subtype ≠ 1} :=
    ⟨e J.val, he J.val J.property⟩
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  have hm := coprime_scalar_model_lower_bound (V := Q)
    (hc.coprime_dvd_right (hi.symm ▸ Y.index_dvd_card)) γ
  have hcount := hs.trans ((Nat.add_le_add (Nat.mul_le_mul_left C (Finite.card_le_of_embedding e))
    (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective g hg))).trans hm)
  refine ⟨?_, hcount⟩
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    change Module.finrank F Q + Module.finrank F L = Module.finrank F V at hh
    omega
  have hB : B.index = p ^ (Module.finrank F V - Module.finrank F L) * Y.index := by
    rw [← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
      splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
      Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
      Subgroup.relIndex_top_right, htop, finrank_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hB]
  change Nat.card Q * Nat.card T = _
  rw [hQ, hi]

set_option maxHeartbeats 1500000 in
/-- Scalar actions of both projected prime-power factors are compared
by carrying each cyclic mark into an elementary factor. -/
theorem split_coprime_two_prime_power_comparison_of_scalar_actions_trivial_bottom
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (hU : IsPGroup q U) (hT : IsPGroup r T)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ (b + 1))
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (χU : U →* (ZMod p)ˣ) (χT : T →* (ZMod p)ˣ)
    (hX : χU.comp X.subtype = 1) (hZ : χT.comp Z.subtype = 1)
    (hρ : quotientModuleAction ρ L hL =
      (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).comp (χU.coprod χT)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let A := Multiplicative ((Fin a → ZMod q) × ZMod q)
  let W := Multiplicative ((Fin b → ZMod r) × ZMod r)
  let M := A × W
  let χ := χU.coprod χT
  let : IsCyclic Fˣ := inferInstance
  have hco : X.index.Coprime Z.index := by
    rw [hi, hj]
    exact hqr.pow _ _
  have hA : Nat.card A = q ^ (a + 1) := by
    change Nat.card ((Fin a → ZMod q) × ZMod q) = _
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card, pow_succ]
  have hW : Nat.card W = r ^ (b + 1) := by
    change Nat.card ((Fin b → ZMod r) × ZMod r) = _
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod r), ZMod.card, pow_succ]
  have hM : Nat.card M = (X.prod Z).index := by
    change Nat.card (A × W) = _
    rw [Nat.card_prod, hA, hW, Subgroup.index_prod, hi, hj]
  obtain ⟨ψ, hψ⟩ := exists_model_scalar_mark hU χU
  obtain ⟨ξ, hξ⟩ := exists_model_scalar_mark hT χT
  let prA : A →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let prW : W →* Multiplicative (ZMod r) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let α := ψ.comp prA
  let β := ξ.comp prW
  let γ := α.coprod β
  obtain ⟨eA, hmarkA⟩ := prime_power_interval_embedding_preserves_cyclic_mark hU X hi χU hX ψ hψ
  obtain ⟨eW, hmarkW⟩ := prime_power_interval_embedding_preserves_cyclic_mark hT Z hj χT hZ ξ hξ
  let i := coprime_product_interval_equiv X Z hco
  let k (z : Subgroup A × Subgroup W) : Subgroup M := z.1.prod z.2
  have hk : Function.Injective k := by
    intro x y he
    apply Prod.ext
    · ext t
      have ht := SetLike.ext_iff.mp he (t, (1 : W))
      change (t ∈ x.1 ∧ (1 : W) ∈ x.2) ↔ (t ∈ y.1 ∧ (1 : W) ∈ y.2) at ht
      simpa only [Subgroup.one_mem, and_true] using ht
    · ext t
      have ht := SetLike.ext_iff.mp he ((1 : A), t)
      change ((1 : A) ∈ x.1 ∧ t ∈ x.2) ↔ ((1 : A) ∈ y.1 ∧ t ∈ y.2) at ht
      simpa only [Subgroup.one_mem, true_and] using ht
  let e : {J : Subgroup (U × T) // X.prod Z ≤ J} ↪ Subgroup M :=
    i.symm.toEmbedding.trans ((eA.prodMap eW).trans ⟨k, hk⟩)
  have he (J : {J : Subgroup (U × T) // X.prod Z ≤ J}) :
      χ.comp J.val.subtype ≠ 1 → γ.comp (e J).subtype ≠ 1 := by
    intro hJ h
    let j := i.symm J
    have hj : J.val = j.1.val.prod j.2.val :=
      (congrArg Subtype.val (i.apply_symm_apply J)).symm.trans
        (coprime_product_interval_equiv_val X Z hco j)
    change γ.comp ((eA j.1).prod (eW j.2)).subtype = 1 at h
    have h' := (coprod_character_trivial_iff α β (eA j.1) (eW j.2)).mp h
    apply hJ
    rw [hj]
    exact (coprod_character_trivial_iff χU χT j.1.val j.2.val).mpr
      ⟨not_not.mp (fun hn => hmarkA j.1 hn h'.1), not_not.mp (fun hn => hmarkW j.2 hn h'.2)⟩
  have hχ (J : Subgroup (U × T)) (h : χ.comp J.subtype = 1) :
      saturatedProjectionAction ρ L J = 1 := by
    apply (saturatedProjectionAction_eq_one_iff_of_invariant ρ L hL J).mpr
    rw [hρ, MonoidHom.comp_assoc, h]
    exact MonoidHom.comp_one _
  let D := Multiplicative Q ⋊[linearActionMulAut ((extensionFieldUnitAction F F Q).comp γ)] M
  exact ⟨D, inferInstance, split_coprime_comparison_of_marked_projection_embedding hc (X.prod Z)
    ρ L (fun k _ => hL k) χ hχ γ hM e he⟩

/-- Scalar actions on both factors admit the comparison with arbitrary bottom actions. -/
theorem split_coprime_two_prime_power_comparison_of_scalar_actions
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (hU : IsPGroup q U) (hT : IsPGroup r T)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ (b + 1))
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (χU : U →* (ZMod p)ˣ) (χT : T →* (ZMod p)ˣ)
    (hρ : quotientModuleAction ρ L hL =
      (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).comp (χU.coprod χT)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  by_cases h : χU.comp X.subtype = 1 ∧ χT.comp Z.subtype = 1
  · exact split_coprime_two_prime_power_comparison_of_scalar_actions_trivial_bottom
      hc hqr hU hT X Z hi hj ρ L hL χU χT h.1 h.2 hρ
  let Y := X.prod Z
  let χ := χU.coprod χT
  have hn : χ.comp Y.subtype ≠ 1 := fun hh =>
    h ((coprod_character_trivial_iff χU χT X Z).mp hh)
  have he : ∃ y : Y, χ y.val ≠ 1 := by
    by_contra! hh
    exact hn (MonoidHom.ext hh)
  obtain ⟨y, hy⟩ := he
  have hy₀ : (χ y.val : ZMod p) ≠ 1 := fun hh => hy (Units.ext hh)
  have hscalar (v : V ⧸ L) : quotientModuleAction ρ L hL y.val v = (χ y.val : ZMod p) • v := by
    rw [hρ]
    rfl
  have hco : X.index.Coprime Z.index := by
    rw [hi, hj]
    exact hqr.pow _ _
  obtain ⟨T₀, _, hcard, hcount⟩ := coprime_product_comparison X Z hco
    (prime_power (Fact.out : q.Prime) X hi) (prime_power (Fact.out : r.Prime) Z hj)
  let : Finite T₀ := Nat.finite_of_card_ne_zero (hcard.symm ▸ Y.index_ne_zero_of_finite)
  exact ⟨Multiplicative (V ⧸ L) × T₀, inferInstance,
    split_total_comparison_of_uniform_projection_bounds Y ρ L (fun k _ => hL k) hcard.symm hcount
      (fun J => split_coprime_projection_fiber_le_of_nontrivial_bottom_scalar hc Y J ρ L hL y
        (χ y.val : ZMod p) hy₀ hscalar)⟩

/-- A scalar-valued linear action on a nonzero module is induced by a
character into the coefficient-field units. -/
theorem exists_unit_character_of_scalar_linear_action
    {G V : Type*} [Group G] [AddCommGroup V] [Nontrivial V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (ρ : G →* V ≃ₗ[ZMod p] V)
    (hρ : ρ.range ≤ (extensionFieldUnitAction (ZMod p) (ZMod p) V).range) :
    ∃ χ : G →* (ZMod p)ˣ, ρ = (extensionFieldUnitAction (ZMod p) (ZMod p) V).comp χ := by
  let F := ZMod p
  let η := extensionFieldUnitAction F F V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hη : Function.Injective η := by
    intro a b hab
    apply Units.ext
    apply smul_left_injective F hv
    exact DFunLike.congr_fun hab v
  let e := MonoidHom.ofInjective hη
  let ρ' := ρ.codRestrict η.range (fun g => hρ ⟨g, rfl⟩)
  let χ := e.symm.toMonoidHom.comp ρ'
  refine ⟨χ, MonoidHom.ext fun g => ?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply (ρ' g))).symm

/-- If the two factor actions take values in scalars on the coefficient
quotient, the mixed prime-power comparison applies without choosing
characters as additional input. -/
theorem split_coprime_two_prime_power_comparison_of_scalar_factor_images
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (hU : IsPGroup q U) (hT : IsPGroup r T)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ (b + 1))
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (h₁ : ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)).range ≤
      (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range)
    (h₂ : ((quotientModuleAction ρ L hL).comp (MonoidHom.inr U T)).range ≤
      (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let η := extensionFieldUnitAction F F Q
  by_cases h : Nontrivial Q
  · let : Nontrivial Q := h
    obtain ⟨χU, hUχ⟩ := exists_unit_character_of_scalar_linear_action (β.comp (MonoidHom.inl U T)) h₁
    obtain ⟨χT, hTχ⟩ := exists_unit_character_of_scalar_linear_action (β.comp (MonoidHom.inr U T)) h₂
    apply split_coprime_two_prime_power_comparison_of_scalar_actions hc hqr hU hT X Z hi hj ρ L hL χU χT
    apply MonoidHom.ext
    intro g
    have hu : β (g.1, 1) = η (χU g.1) := DFunLike.congr_fun hUχ g.1
    have ht : β (1, g.2) = η (χT g.2) := DFunLike.congr_fun hTχ g.2
    have he : g = (g.1, 1) * (1, g.2) := Prod.ext (mul_one _).symm (one_mul _).symm
    change β g = η (χU g.1 * χT g.2)
    conv_lhs => rw [he, map_mul, hu, ht]
    exact (η.map_mul _ _).symm
  · let : Subsingleton Q := not_nontrivial_iff_subsingleton.mp h
    exact split_coprime_two_prime_power_comparison_of_scalar_actions hc hqr hU hT X Z hi hj ρ L hL
      1 1 (MonoidHom.ext fun _ => LinearEquiv.ext fun _ => Subsingleton.elim _ _)

/-- A split comparison transfers from any subgroup transitive on the
projected coset space. -/
theorem lift_split_comparison_of_transitive_projection
    {G V T : Type} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) (f : T →* G) (hf : Function.Injective f)
    (ht : ∀ g : G, ∃ t : T, ∃ y ∈ Y, f t * y = g)
    (comparison :
      let E' := Multiplicative V ⋊[linearActionMulAut (ρ.comp f)] T
      let B' := splitCoordinateSubgroup (Y.comap f) (ρ.comp f) L (fun k hk => hL (f k) hk)
      ∃ (D : Type) (_ : Group D), Nat.card D = B'.index ∧
        Nat.card {K : Subgroup E' // B' ≤ K} ≤ Nat.card (Subgroup D)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let E' := Multiplicative V ⋊[linearActionMulAut (ρ.comp f)] T
  let B' := splitCoordinateSubgroup (Y.comap f) (ρ.comp f) L (fun k hk => hL (f k) hk)
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite E' := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let ι : E' →* E := SemidirectProduct.map (MonoidHom.id (Multiplicative V)) f (fun _ => rfl)
  have hι : Function.Injective ι := by
    intro x y he
    have hl := congrArg (fun z : E => z.left) he
    have hr := congrArg (fun z : E => z.right) he
    exact SemidirectProduct.ext hl (hf hr)
  let H := ι.range
  let e := MonoidHom.ofInjective hι
  have hH : H = f.range.comap (SemidirectProduct.rightHom : E →* G) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.right, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨⟨x.left, t⟩, SemidirectProduct.ext rfl ht⟩
  have htE : ∀ x : E, ∃ h ∈ H, ∃ b ∈ B, h * b = x := by
    rw [hH]
    apply transitive_preimage_of_factorization SemidirectProduct.rightHom B f.range
    rw [splitCoordinateSubgroup_map_right]
    intro g
    obtain ⟨t, y, hy, he⟩ := ht g
    exact ⟨f t, ⟨t, rfl⟩, y, hy, he⟩
  have hB : B'.map e.toMonoidHom = B.subgroupOf H := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      obtain ⟨x, rfl⟩ := e.surjective z
      exact ⟨x, hz, rfl⟩
  apply lift_comparison B H htE
  apply lift_comparison_equiv e.symm (B.subgroupOf H)
  have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id E' :=
    MonoidHom.ext e.symm_apply_apply
  rw [← hB, Subgroup.map_map, hcomp, Subgroup.map_id]
  exact comparison

/-- Transitive Sylow subgroups extend the scalar-factor comparison to
ambient factors of arbitrary finite orders. -/
theorem split_coprime_two_prime_power_comparison_of_scalar_factor_images_via_sylow
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ (b + 1))
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (h₁ : ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)).range ≤
      (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range)
    (h₂ : ((quotientModuleAction ρ L hL).comp (MonoidHom.inr U T)).range ≤
      (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let P : Sylow q U := Classical.choice inferInstance
  let R : Sylow r T := Classical.choice inferInstance
  let U' := (P : Subgroup U)
  let T' := (R : Subgroup T)
  let X' := X.subgroupOf U'
  let Z' := Z.subgroupOf T'
  let f := U'.subtype.prodMap T'.subtype
  have hf : Function.Injective f := fun _ _ he =>
    Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  have hco : p.Coprime (Nat.card (U' × T')) := by
    obtain ⟨n, hn⟩ := P.isPGroup'.exists_card_eq
    obtain ⟨m, hm⟩ := R.isPGroup'.exists_card_eq
    rw [Nat.card_prod, hn, hm]
    exact (hpq.pow_right _).mul_right (hpr.pow_right _)
  have htrans (g : U × T) : ∃ t : U' × T', ∃ y ∈ X.prod Z, f t * y = g := by
    obtain ⟨u, hu, x, hx, he⟩ := sylow_transitive X hi P g.1
    obtain ⟨t, ht, z, hz, hf⟩ := sylow_transitive Z hj R g.2
    exact ⟨(⟨u, hu⟩, ⟨t, ht⟩), (x, z), ⟨hx, hz⟩, Prod.ext he hf⟩
  have hX' : X'.index = q ^ (a + 1) :=
    (restrict_index X U' (sylow_transitive X hi P)).trans hi
  have hZ' : Z'.index = r ^ (b + 1) :=
    (restrict_index Z T' (sylow_transitive Z hj R)).trans hj
  have hL' (g : U' × T') : ∀ v ∈ L, (ρ.comp f) g v ∈ L := hL (f g)
  apply lift_split_comparison_of_transitive_projection (X.prod Z) ρ L (fun k _ => hL k) f hf htrans
  apply split_coprime_two_prime_power_comparison_of_scalar_factor_images
    hco hqr P.isPGroup' R.isPGroup' X' Z' hX' hZ' (ρ.comp f) L hL'
  · rintro x ⟨g, rfl⟩
    exact h₁ ⟨g.val, rfl⟩
  · rintro x ⟨g, rfl⟩
    exact h₂ ⟨g.val, rfl⟩

end LeftToSolve.MO242299
