import MixedCoprimeMovingComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

theorem coprime_relative_index_cast_ne_zero {G : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] (hc : p.Coprime (Nat.card G)) (Y J : Subgroup G) (hYJ : Y ≤ J) :
    (Y.relIndex J : ZMod p) ≠ 0 := by
  intro hz
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hc)
    (((ZMod.natCast_eq_zero_iff _ _).mp hz).trans
      ((Subgroup.relIndex_dvd_index_of_le hYJ).trans Y.index_dvd_card))

set_option maxHeartbeats 1500000 in
/-- Count a coprime split model from lower bounds on marked and unmarked projection fibers. -/
theorem coprime_scalar_model_lower_bound_for_marked_projections {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G))
    (ρ : G →* V ≃ₗ[ZMod p] V) (P : Subgroup G → Prop) {n₀ : ℕ}
    (hsize : Nat.card (Submodule (ZMod p) V) ≤ n₀)
    (hinactive : ∀ J : Subgroup G, ¬ P J → ρ.comp J.subtype = 1)
    (hactive : ∀ (J : Subgroup G) (_ : P J)
      [Fintype {z : SplitIntervalCoordinates ⊥ ρ ⊥ // z.val.1 = J}],
      n₀ ≤ ∑ z : {z : SplitIntervalCoordinates ⊥ ρ ⊥ // z.val.1 = J},
        splitCoordinateMultiplicity ⊥ ρ ⊥ z.val) :
    let C₀ := Nat.card (Submodule (ZMod p) V)
    C₀ * Nat.card (Subgroup G) + (n₀ - C₀) *
      Nat.card {J : Subgroup G // P J} ≤
        Nat.card (Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) := by
  classical
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let C := SplitIntervalCoordinates (⊥ : Subgroup G) ρ (⊥ : Submodule F V)
  let h0 : ∀ g ∈ (⊥ : Subgroup G), ∀ v ∈ (⊥ : Submodule F V), ρ g v ∈ (⊥ : Submodule F V) :=
    fun g _ v hv => by
      have hv' : v = 0 := by simpa only [Submodule.mem_bot] using hv
      rw [hv', map_zero]
      exact Submodule.zero_mem _
  have hb : splitCoordinateSubgroup (⊥ : Subgroup G) ρ (⊥ : Submodule F V) h0 = (⊥ : Subgroup E) := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hl, hr⟩
      have hl' : Multiplicative.toAdd x.left = 0 := by simpa only [Submodule.mem_bot] using hl
      exact Subgroup.mem_bot.mpr (SemidirectProduct.ext (congrArg Multiplicative.ofAdd hl')
        (Subgroup.mem_bot.mp hr))
    · intro hx
      rw [Subgroup.mem_bot.mp hx]
      exact Subgroup.one_mem _
  let C₀ := Nat.card (Submodule F V)
  let n := n₀ - C₀
  let Z := {K : Subgroup E // splitCoordinateSubgroup (⊥ : Subgroup G) ρ (⊥ : Submodule F V) h0 ≤ K}
  let f (K : Z) := K.val.map SemidirectProduct.rightHom
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype (Submodule F V) := Fintype.ofFinite _
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let : Fintype {J : Subgroup G // P J} := Fintype.ofFinite _
  have hn : C₀ + n = n₀ := by
    change C₀ ≤ _ at hsize
    dsimp [n]
    omega
  have hbound (J : Subgroup G) :
      C₀ + (if P J then n else 0) ≤ Nat.card {K // f K = J} := by
    let T := {z : C // z.val.1 = J}
    let : Fintype T := Fintype.ofFinite _
    change _ ≤ Nat.card {K : Z // K.val.map SemidirectProduct.rightHom = J}
    rw [split_projection_fiber_card_eq_coordinate_sum_of_indices ⊥ ρ ⊥ h0
      (coprime_relative_index_cast_ne_zero hc ⊥) J]
    by_cases h : P J
    · rw [if_pos h, hn]
      exact hactive J h
    · rw [if_neg h, add_zero]
      have htriv := hinactive J h
      let g (D : Submodule F V) : T := ⟨⟨(J, D), bot_le, bot_le, by
        intro x hx v hv
        have he := DFunLike.congr_fun htriv (⟨x, hx⟩ : J)
        change ρ x = 1 at he
        rw [he]
        exact hv⟩, rfl⟩
      have hg : Function.Injective g := fun _ _ he => congrArg (fun z : T => z.val.val.2) he
      have hsum (D : Submodule F V) : splitCoordinateMultiplicity ⊥ ρ ⊥ (g D).val = 1 := by
        apply splitCoordinateMultiplicity_eq_one_of_quotient_action_eq_one
        apply (quotient_action_eq_one_iff_sub_mem (ρ.comp J.subtype) D _).mpr
        intro x v
        rw [htriv]
        change v - v ∈ D
        rw [sub_self]
        exact Submodule.zero_mem _
      calc
        _ = ∑ D : Submodule F V, splitCoordinateMultiplicity ⊥ ρ ⊥ (g D).val := by
          simp [hsum, C₀, Nat.card_eq_fintype_card]
        _ = ∑ z ∈ Finset.univ.image g, splitCoordinateMultiplicity ⊥ ρ ⊥ z.val := by
          rw [Finset.sum_image hg.injOn]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcE : Nat.card Z = Nat.card (Subgroup E) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv
      (p := fun K : Subgroup E => splitCoordinateSubgroup (⊥ : Subgroup G) ρ (⊥ : Submodule F V) h0 ≤ K)
      (fun K => by rw [hb]; exact bot_le))
  change C₀ * Nat.card (Subgroup G) + n * Nat.card {J : Subgroup G // P J} ≤ _
  rw [← hcE, ← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  calc
    _ = ∑ J : Subgroup G, (C₀ + if P J then n else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hI : Fintype.card {J : Subgroup G // P J} =
          (Finset.univ.filter (fun j : Subgroup G => P j)).card :=
        Fintype.card_subtype _
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hI, Nat.card_eq_fintype_card, Nat.cast_id]
      simp only [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun J _ => hbound J)

set_option maxHeartbeats 1500000 in
/-- A scalar action realizes the full codimension weights on each projection where the character is nontrivial. -/
theorem coprime_scalar_model_lower_bound {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (χ : G →* (ZMod p)ˣ)
    [Fintype (Submodule (ZMod p) V)] :
    let F := ZMod p
    let C := Nat.card (Submodule F V)
    let R := ∑ D : Submodule F V, p ^ (Module.finrank F V - Module.finrank F D)
    let ρ := (extensionFieldUnitAction F F V).comp χ
    C * Nat.card (Subgroup G) + (R - C) * Nat.card {J : Subgroup G // χ.comp J.subtype ≠ 1} ≤
      Nat.card (Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) := by
  classical
  have hsize : Nat.card (Submodule (ZMod p) V) ≤
      ∑ D : Submodule (ZMod p) V, p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) D) := by
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _ : Submodule (ZMod p) V, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  refine coprime_scalar_model_lower_bound_for_marked_projections hc _ (fun J => χ.comp J.subtype ≠ 1)
    hsize ?_ (fun J h _ => (scalar_active_projection_coordinate_sum_eq_codimension_weights χ J h).ge)
  intro J h
  have hχ := not_not.mp h
  apply MonoidHom.ext
  intro g
  change extensionFieldUnitAction (ZMod p) (ZMod p) V (χ g.val) = 1
  have hg : χ g.val = 1 := DFunLike.congr_fun hχ g
  rw [hg, map_one]

set_option maxHeartbeats 1500000 in
/-- The full codimension weights bound every projection fiber of the source. -/
theorem coprime_projection_fiber_le_codimension_weights {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    [Fintype (Submodule (ZMod p) (V ⧸ L))] (J : Subgroup G) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      ∑ D : Submodule (ZMod p) (V ⧸ L), p ^ (Module.finrank (ZMod p) (V ⧸ L) - Module.finrank (ZMod p) D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype T := Fintype.ofFinite _
  obtain ⟨f, hf, hb⟩ := exists_weighted_coefficient_coordinate_embedding Y ρ L J
  let w (D : Submodule F Q) := p ^ (Module.finrank F Q - Module.finrank F D)
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L hL
    (coprime_relative_index_cast_ne_zero hc Y) J]
  calc
    _ ≤ ∑ z : T, w (f z) := Finset.sum_le_sum (fun z _ => (hb z).2)
    _ = ∑ D ∈ Finset.univ.image f, w D := (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ D, w D := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- In the bottom projection, each kernel coordinate has multiplicity one. -/
theorem split_bottom_projection_le_submodules {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = Y} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = Y} := Fintype.ofFinite _
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L hL
    (coprime_relative_index_cast_ne_zero hc Y) Y]
  apply split_projection_coordinate_sum_le_of_unit_multiplicity
  intro z
  have ht : Y.subgroupOf z.val.val.1 = ⊤ := by
    have h : z.val.val.1 = Y := z.property
    rw [h, Subgroup.subgroupOf_self]
  unfold splitCoordinateMultiplicity
  dsimp only
  rw [ht, Submodule.comap_subtype_self]
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y => ?_⟩, ⟨0⟩⟩
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_top : v ∈ ⊤)).trans
    ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_top : w ∈ ⊤)).symm

private theorem card_subtype_ne {A : Type*} [Finite A] (x : A) :
    Nat.card {y : A // y ≠ x} = Nat.card A - 1 := by
  classical
  let : Fintype A := Fintype.ofFinite _
  let : Fintype {y : A // y = x} := Fintype.ofFinite _
  let : Fintype {y : A // y ≠ x} := Fintype.ofFinite _
  let : Unique {y : A // y = x} :=
    { default := ⟨x, rfl⟩, uniq := fun y => Subtype.ext y.property }
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_unique]

/-- A faithful scalar comparison for the projected interval also compares
the full interval through any coprime elementary layer. -/
theorem split_coprime_comparison_of_faithful_scalar_model
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L)
    (hi : Nat.card T = Y.index)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T))
    (χ : T →* (ZMod p)ˣ) (hχ : Function.Injective χ) :
    let F := ZMod p
    let Q := V ⧸ L
    let D := Multiplicative Q ⋊[linearActionMulAut ((extensionFieldUnitAction F F Q).comp χ)] T
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let D := Multiplicative Q ⋊[linearActionMulAut ((extensionFieldUnitAction F F Q).comp χ)] T
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  let C := Nat.card (Submodule F Q)
  let R := ∑ W : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F W)
  let I := {J : Subgroup G // Y ≤ J}
  let y : I := ⟨Y, le_rfl⟩
  have hrs : C ≤ R := by
    change Nat.card (Submodule F Q) ≤ _
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _ : Submodule F Q, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  have hb (J : Subgroup G) :
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        C + (if J ≠ Y then R - C else 0) := by
    by_cases hj : J = Y
    · subst J
      rw [if_neg (not_not.mpr rfl), add_zero]
      exact split_bottom_projection_le_submodules hc Y ρ L hL
    · rw [if_pos hj, Nat.add_sub_of_le hrs]
      exact coprime_projection_fiber_le_codimension_weights hc Y ρ L hL J
  have hs := split_interval_card_le_of_marked_projection_bounds Y ρ L hL
    (fun J => J ≠ Y) C (R - C) (fun J => by
      by_cases h : J = Y <;> simpa [h] using hb J)
  have hmark (J : Subgroup T) : χ.comp J.subtype ≠ 1 ↔ J ≠ ⊥ := by
    constructor
    · rintro h rfl
      apply h
      apply MonoidHom.ext
      intro t
      have ht : t.val = 1 := Subgroup.mem_bot.mp t.property
      change χ t.val = 1
      rw [ht, map_one]
    · intro hn h
      apply hn
      apply le_antisymm _ bot_le
      intro t ht
      apply Subgroup.mem_bot.mpr
      apply hχ
      simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, MonoidHom.one_apply, map_one]
        using DFunLike.congr_fun h (⟨t, ht⟩ : J)
  have hm := coprime_scalar_model_lower_bound (V := Q)
    (hc.coprime_dvd_right (hi.symm ▸ Y.index_dvd_card)) χ
  have hsrc : Nat.card {J : I // J.val ≠ Y} = Nat.card I - 1 := by
    rw [← card_subtype_ne y]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun J =>
      ⟨fun h k => h (congrArg Subtype.val k), fun h k => h (Subtype.ext k)⟩)
  have htgt : Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} = Nat.card (Subgroup T) - 1 :=
    (Nat.card_congr (Equiv.subtypeEquivRight hmark)).trans (card_subtype_ne ⊥)
  refine ⟨?_, ?_⟩
  · have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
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
  · change Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D)
    change Nat.card {K : Subgroup E // B ≤ K} ≤ C * Nat.card I + (R - C) * _ at hs
    change C * Nat.card (Subgroup T) + (R - C) * _ ≤ Nat.card (Subgroup D) at hm
    rw [hsrc] at hs
    rw [htgt] at hm
    exact hs.trans ((Nat.add_le_add (Nat.mul_le_mul_left C he)
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right he 1))).trans hm)

private theorem coprime_character_coprod_injective {A B C : Type*}
    [Group A] [Group B] [CommGroup C] (hc : (Nat.card A).Coprime (Nat.card B))
    (f : A →* C) (g : B →* C) (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (f.coprod g) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  change f x.1 * g x.2 = 1 at hx
  have he : f x.1 = (g x.2)⁻¹ := eq_inv_of_mul_eq_one_left hx
  have ha : orderOf (f x.1) ∣ Nat.card A :=
    (orderOf_map_dvd f x.1).trans (orderOf_dvd_natCard x.1)
  have hb : orderOf (f x.1) ∣ Nat.card B := by
    rw [he, orderOf_inv]
    exact (orderOf_map_dvd g x.2).trans (orderOf_dvd_natCard x.2)
  have ha₁ : f x.1 = 1 := orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd ha hb))
  exact Prod.ext (hf (ha₁.trans f.map_one.symm)) (hg (by rw [ha₁, one_mul] at hx; exact hx.trans g.map_one.symm))

/-- Prime indices in the two projected factors permit the faithful
scalar comparison when both primes divide the order of the field units. -/
theorem split_coprime_two_prime_comparison_of_scalar_units
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q) (hj : Z.index = r)
    (hq : q ∣ p - 1) (hr : r ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ X.prod Z, ∀ v ∈ L, ρ g v ∈ L) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L hL
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let A := Multiplicative (Fin 1 → ZMod q)
  let B := Multiplicative (Fin 1 → ZMod r)
  have hA : Nat.card A = q := by
    change Nat.card (Fin 1 → ZMod q) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card, pow_one]
  have hB : Nat.card B = r := by
    change Nat.card (Fin 1 → ZMod r) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod r), ZMod.card, pow_one]
  let eA : A ≃* Multiplicative (ZMod q) :=
    (LinearEquiv.ofFinrankEq (Fin 1 → ZMod q) (ZMod q)
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_self])).toAddEquiv.toMultiplicative
  let eB : B ≃* Multiplicative (ZMod r) :=
    (LinearEquiv.ofFinrankEq (Fin 1 → ZMod r) (ZMod r)
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_self])).toAddEquiv.toMultiplicative
  have hq' : q ∣ Nat.card (ZMod p) - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card]; exact hq
  have hr' : r ∣ Nat.card (ZMod p) - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card]; exact hr
  obtain ⟨f, hf⟩ := exists_injective_prime_character_into_field_units hq'
  obtain ⟨g, hg⟩ := exists_injective_prime_character_into_field_units hr'
  let χ := (f.comp eA.toMonoidHom).coprod (g.comp eB.toMonoidHom)
  have hχ : Function.Injective χ :=
    coprime_character_coprod_injective (by rw [hA, hB]; exact hqr) _ _
      (hf.comp eA.injective) (hg.comp eB.injective)
  obtain ⟨iA, _⟩ := prime_power_interval_rank_embedding X (hi.trans (pow_one q).symm)
  obtain ⟨iB, _⟩ := prime_power_interval_rank_embedding Z (hj.trans (pow_one r).symm)
  have hidx : Nat.card (A × B) = (X.prod Z).index := by
    rw [Nat.card_prod, hA, hB, Subgroup.index_prod, hi, hj]
  have hcount : Nat.card {J : Subgroup (U × T) // X.prod Z ≤ J} ≤ Nat.card (Subgroup (A × B)) := by
    rw [coprime_product_interval_card X Z (by rw [hi, hj]; exact hqr)]
    let j (z : Subgroup A × Subgroup B) : Subgroup (A × B) := z.1.prod z.2
    have hj' : Function.Injective j := by
      intro x y he
      apply Prod.ext
      · ext a
        simpa only [j, Subgroup.mem_prod, Subgroup.one_mem, and_true] using
          SetLike.ext_iff.mp he (a, (1 : B))
      · ext b
        simpa only [j, Subgroup.mem_prod, Subgroup.one_mem, true_and] using
          SetLike.ext_iff.mp he ((1 : A), b)
    exact (Nat.mul_le_mul (Finite.card_le_of_embedding iA) (Finite.card_le_of_embedding iB)).trans
      ((Nat.card_prod (Subgroup A) (Subgroup B)).symm.trans_le (Nat.card_le_card_of_injective j hj'))
  let D := Multiplicative (V ⧸ L) ⋊[linearActionMulAut
    ((extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).comp χ)] (A × B)
  exact ⟨D, inferInstance,
    split_coprime_comparison_of_faithful_scalar_model hc (X.prod Z) ρ L hL hidx hcount χ hχ⟩

/-- Apply the faithful scalar model after transitive restriction of
the original extension to a projected subgroup of coprime order. -/
theorem coprime_restricted_comparison_of_faithful_scalar_model
    {G E V T : Type*} [Group G] [Finite G] [Group E] [Finite E] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ x ∈ B.map S.rightHom, t * x = g)
    (hi : Nat.card T = ((B.map S.rightHom).subgroupOf P).index)
    (he : Nat.card {J : Subgroup P // (B.map S.rightHom).subgroupOf P ≤ J} ≤ Nat.card (Subgroup T))
    (χ : T →* (ZMod p)ˣ) (hχ : Function.Injective χ) :
    let F := ZMod p
    let L : Submodule F V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
    let Q := V ⧸ L
    let D := Multiplicative Q ⋊[linearActionMulAut ((extensionFieldUnitAction F F Q).comp χ)] T
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let Y := (B.map S.rightHom).subgroupOf P
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let A := Multiplicative V ⋊[linearActionMulAut ρ] P
  let : Finite A := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hindex, f, _⟩ := coprime_restricted_linear_interval S B P hc ht
  obtain ⟨hcard, hcount⟩ := split_coprime_comparison_of_faithful_scalar_model hc Y ρ L hL hi he χ hχ
  exact ⟨hcard.trans hindex, (Finite.card_le_of_embedding f).trans hcount⟩

end LeftToSolve.MO242299
