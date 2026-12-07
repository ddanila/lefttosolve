import MixedCoprimeUnitComparison
import MixedCoprimeLineComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

theorem top_card_cast_ne_zero_of_coprime {G : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] [Fintype (⊤ : Subgroup G)]
    (hc : p.Coprime (Nat.card G)) : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0 := by
  intro hz
  have hh := (ZMod.natCast_eq_zero_iff _ _).mp hz
  rw [← Nat.card_eq_fintype_card, Subgroup.card_top] at hh
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hc) hh

private theorem unit_character_eq_one_of_coprime_orders {G : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] (hc : (Nat.card G).Coprime (p - 1)) (χ : G →* (ZMod p)ˣ) :
    χ = 1 := by
  apply MonoidHom.ext
  intro g
  have hd := (orderOf_map_dvd χ g).trans (orderOf_dvd_natCard g)
  have he : orderOf (χ g) ∣ p - 1 := by
    have hh := orderOf_dvd_natCard (χ g)
    rwa [Nat.card_eq_fintype_card, ZMod.card_units] at hh
  exact orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hd he))

/-- If the group order is prime to the characteristic and the field-unit
order, the moving summand has no invariant sections of dimension one. -/
theorem finrank_invariant_moving_section_ne_one
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype (⊤ : Subgroup G)]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) (A D : Submodule (ZMod p) V) (hAD : A ≤ D)
    (hDW : D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker)
    (hA : ∀ g, ∀ v ∈ A, ρ g v ∈ A) (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    Module.finrank (ZMod p) D - Module.finrank (ZMod p) A ≠ 1 := by
  intro hdim
  let F := ZMod p
  let σ := restrictLinearAction ρ D hD
  let A₀ := A.comap D.subtype
  have hA₀ (g : G) : ∀ v ∈ A₀, σ g v ∈ A₀ := fun v hv => hA g v.val hv
  obtain ⟨C, hC, hCinv⟩ := exists_invariant_complement_of_coprime_card hc σ A₀ hA₀
  have hAeq : Module.finrank F A₀ = Module.finrank F A :=
    (Submodule.comapSubtypeEquivOfLe hAD).finrank_eq
  have hfin := Submodule.finrank_add_eq_of_isCompl hC
  change Module.finrank F A₀ + Module.finrank F C = Module.finrank F D at hfin
  have hone : Module.finrank F C = 1 := by
    change Module.finrank F D - Module.finrank F A = 1 at hdim
    rw [hAeq] at hfin
    omega
  let e : C ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (hone.trans (Module.finrank_self F).symm)
  obtain ⟨χ, hχ⟩ := exists_scalar_character_of_invariant_line σ C hCinv e
  have hχ₁ := unit_character_eq_one_of_coprime_orders hu χ
  have hne : C ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hone
    contradiction
  obtain ⟨x, hxC, hx₀⟩ := C.ne_bot_iff.mp hne
  have hfix (g : G) : ρ g x.val = x.val := by
    have hh := hχ g ⟨x, hxC⟩
    rw [hχ₁, MonoidHom.one_apply, Units.val_one, one_mul] at hh
    exact congrArg (fun z : C => z.val.val) (e.injective hh)
  have hz : subgroup_average (⊤ : Subgroup G) ρ x.val = 0 := hDW x.property
  have he := subgroup_average_eq_self_of_fixed (⊤ : Subgroup G) ρ
    (top_card_cast_ne_zero_of_coprime hc) x.val (fun g => hfix g.val)
  exact hx₀ (Subtype.ext (he.symm.trans hz))

/-- A nonzero moving space of dimension at most three is irreducible
when the group order is coprime to the field-unit order. -/
theorem small_moving_invariant_submodule_eq_bot_or_top
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype (⊤ : Subgroup G)]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V)
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker ≤ 3)
    (D : Submodule (ZMod p) V) (hDW : D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker)
    (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    D = ⊥ ∨ D = (subgroup_average (⊤ : Subgroup G) ρ).ker := by
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  change Module.finrank (ZMod p) W ≤ 3 at hw
  by_cases hb : D = ⊥
  · exact Or.inl hb
  by_cases ht : D = W
  · exact Or.inr ht
  have hd₀ : 0 < Module.finrank (ZMod p) D :=
    Nat.pos_of_ne_zero (fun hz => hb (Submodule.finrank_eq_zero.mp hz))
  have hd₁ : Module.finrank (ZMod p) D ≠ 1 := by
    have h := finrank_invariant_moving_section_ne_one hc hu ρ ⊥ D bot_le hDW
      (fun g v hv => by simpa only [Submodule.mem_bot, map_zero] using congrArg (ρ g) hv) hD
    simpa only [finrank_bot, Nat.sub_zero] using h
  have hdW : Module.finrank (ZMod p) D < Module.finrank (ZMod p) W :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hDW ht)
  have hW (g : G) (v : V) (hv : v ∈ W) : ρ g v ∈ W := by
    change subgroup_average (⊤ : Subgroup G) ρ (ρ g v) = 0
    rw [← subgroup_average_commutes, show subgroup_average (⊤ : Subgroup G) ρ v = 0 from hv, map_zero]
  have h := finrank_invariant_moving_section_ne_one hc hu ρ D W hDW le_rfl hD hW
  omega

/-- The saturated moving codimension bounds multiplicities for any coprime projection. -/
theorem splitCoordinateMultiplicity_le_saturated_moving_codim_power_of_coprime_order {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (z : SplitIntervalCoordinates Y ρ L) [Fintype (⊤ : Subgroup z.val.1)] :
    let τ := saturatedProjectionAction ρ L z.val.1
    let M := invariantSpan (ρ.comp z.val.1.subtype) L
    let W := (subgroup_average (⊤ : Subgroup z.val.1) τ).ker
    splitCoordinateMultiplicity Y ρ L z ≤
      p ^ (Module.finrank (ZMod p) W - Module.finrank (ZMod p) (z.val.2.map M.mkQ ⊓ W : Submodule _ _)) := by
  let J := z.val.1
  let ρ' := ρ.comp J.subtype
  let M := invariantSpan ρ' L
  let D := z.val.2
  let α := saturatedProjectionAction ρ L J
  let β := quotientModuleAction ρ' D (fun g => z.property.2.2 g.val g.property)
  have hMD := invariantSpan_le ρ' z.property.2.1 (fun g => z.property.2.2 g.val g.property)
  let f := M.mapQ D LinearMap.id hMD
  have hf : Function.Surjective f := by
    intro w
    obtain ⟨v, rfl⟩ := D.mkQ_surjective w
    exact ⟨M.mkQ v, rfl⟩
  have he (g : J) (v : V ⧸ M) : f (α g v) = β g (f v) := by
    obtain ⟨x, rfl⟩ := M.mkQ_surjective v
    rfl
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hr := top_card_cast_ne_zero_of_coprime (hc.coprime_dvd_right hdiv)
  refine (relative_fixed_quotient_card_le_averaging_kernel (Y.subgroupOf J) β hr).trans ?_
  apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
  rw [← averaging_kernel_map_eq_of_equivariant_surjective α β hr f hf he]
  let W := (subgroup_average (⊤ : Subgroup J) α).ker
  have hk : f.ker = D.map M.mkQ := by
    change (M.mapQ D LinearMap.id hMD).ker = D.map M.mkQ
    rw [Submodule.ker_mapQ, Submodule.comap_id]
  have hx := LinearMap.finrank_range_add_finrank_ker (f.comp W.subtype)
  have hi := (Submodule.comapSubtypeEquivOfLe
    (show D.map M.mkQ ⊓ W ≤ W from inf_le_right)).finrank_eq
  rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq] at hi
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, hk, hi] at hx
  change Module.finrank (ZMod p) (W.map f) ≤
    Module.finrank (ZMod p) W - Module.finrank (ZMod p) (D.map M.mkQ ⊓ W : Submodule _ _)
  omega

set_option maxHeartbeats 1500000 in
/-- Sum the moving codimension weights for an arbitrary coprime projected action. -/
theorem split_projection_coordinate_sum_le_of_coprime_moving_weights {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (d : ℕ)
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        d) (c₀ : ℕ)
    (hzero : ∀ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      z.val.val.2.map (invariantSpan (ρ.comp J.subtype) L).mkQ ⊓
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker = ⊥ →
      splitCoordinateMultiplicity Y ρ L z.val ≤ c₀) :
    let M := invariantSpan (ρ.comp J.subtype) L
    let τ := saturatedProjectionAction ρ L J
    let A := linear_fixed_submodule ⊤ τ
    let W := (subgroup_average (⊤ : Subgroup J) τ).ker
    let I := {D : Submodule (ZMod p) (V ⧸ M) // D ≤ W ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}
    let _ : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
    let _ : Fintype I := Fintype.ofFinite _
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤
      Nat.card (Submodule (ZMod p) A) * ∑ D : I,
        (if D.val = ⊥ then c₀ else p ^ (d - Module.finrank (ZMod p) D.val)) := by
  classical
  let F := ZMod p
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let A := linear_fixed_submodule ⊤ τ
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let I := {D : Submodule F (V ⧸ M) // D ≤ W ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}
  let : Fintype I := Fintype.ofFinite _
  let : Fintype (Submodule F A) := Fintype.ofFinite _
  let D (z : T) := z.val.val.2
  let X (z : T) := (D z).map M.mkQ
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hr := top_card_cast_ne_zero_of_coprime (hc.coprime_dvd_right hdiv)
  have hD (z : T) (g : J) : ∀ v ∈ D z, σ g v ∈ D z := fun v hv =>
    z.val.property.2.2 g.val (z.property.symm ▸ g.property) v hv
  have hMD (z : T) : M ≤ D z := invariantSpan_le σ z.val.property.2.1 (hD z)
  have hX (z : T) := invariant_map_mkQ σ M (D z) (invariantSpan_invariant σ L) (hD z)
  let f (z : T) : Submodule F A × I :=
    ((X z).comap A.subtype, ⟨X z ⊓ W, inf_le_right, fun g v hv => ⟨hX z g v hv.1, by
      change subgroup_average (⊤ : Subgroup J) τ (τ g v) = 0
      rw [← subgroup_average_commutes, show subgroup_average (⊤ : Subgroup J) τ v = 0 from hv.2,
        map_zero]⟩⟩)
  have hsplit (z : T) : X z = (X z ⊓ A) ⊔ (X z ⊓ W) := by
    have hh := (invariant_submodule_eq_fixed_sup_moving (⊤ : Subgroup J) τ hr (X z)
      (fun g _ => hX z g)).1
    rwa [subgroup_average_range ⊤ τ hr] at hh
  have hf : Function.Injective f := by
    intro x y he
    have h₁ := congrArg (fun z : Submodule F A × I => z.1.map A.subtype) he
    change ((X x).comap A.subtype).map A.subtype = ((X y).comap A.subtype).map A.subtype at h₁
    rw [Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype] at h₁
    have h₂ : X x ⊓ W = X y ⊓ W := congrArg (fun z : Submodule F A × I => z.2.val) he
    have hfix : X x ⊓ A = X y ⊓ A := by simpa only [inf_comm] using h₁
    have hXY : X x = X y := (hsplit x).trans ((congrArg₂ (· ⊔ ·) hfix h₂).trans (hsplit y).symm)
    have hh := congrArg (fun U : Submodule F (V ⧸ M) => U.comap M.mkQ) hXY
    change ((D x).map M.mkQ).comap M.mkQ = ((D y).map M.mkQ).comap M.mkQ at hh
    rw [Submodule.comap_map_eq, Submodule.comap_map_eq, Submodule.ker_mkQ,
      sup_eq_left.mpr (hMD x), sup_eq_left.mpr (hMD y)] at hh
    exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm) hh))
  let w (U : I) := if U.val = ⊥ then c₀ else p ^ (d - Module.finrank F U.val)
  have hbound (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ w (f z).2 := by
    have hbounded : ∀ z' : SplitIntervalCoordinates Y ρ L, z'.val.1 = J →
        splitCoordinateMultiplicity Y ρ L z' ≤ p ^ (d -
          Module.finrank F (z'.val.2.map M.mkQ ⊓ W : Submodule F (V ⧸ M))) := by
      rintro ⟨⟨J', D'⟩, hp⟩ he
      change J' = J at he
      subst J'
      have hh := splitCoordinateMultiplicity_le_saturated_moving_codim_power_of_coprime_order hc Y ρ L
        (⟨(J, D'), hp⟩ : SplitIntervalCoordinates Y ρ L)
      change _ ≤ p ^ (Module.finrank F W - _) at hh
      rwa [hw] at hh
    by_cases hz : (f z).2.val = ⊥
    · exact (hzero z hz).trans_eq (if_pos hz).symm
    · exact (hbounded z.val z.property).trans_eq (if_neg hz).symm
  calc
    _ ≤ ∑ z : T, w (f z).2 := Finset.sum_le_sum (fun z _ => hbound z)
    _ = ∑ z ∈ Finset.univ.image f, w z.2 := by rw [Finset.sum_image hf.injOn]
    _ ≤ ∑ z : Submodule F A × I, w z.2 := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = Nat.card (Submodule F A) * ∑ z : I, w z := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_id]

private theorem card_submodule_le_of_finrank_le {A V : Type*}
    [AddCommGroup A] [Finite A] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) A ≤ Module.finrank (ZMod p) V) :
    Nat.card (Submodule (ZMod p) A) ≤ Nat.card (Submodule (ZMod p) V) := by
  obtain ⟨f, hf⟩ := (finrank_le_iff_exists_linearMap (R := ZMod p) (M := A) (M' := V)).mp hd
  exact Nat.card_le_card_of_injective (Submodule.map f) (Submodule.map_injective_of_injective hf)

/-- The subspaces of the full coefficient quotient absorb the fixed-space
count times the weight of an irreducible moving summand. -/
theorem card_fixed_submodules_mul_irreducible_weight_le
    {A W V : Type*} [AddCommGroup A] [Finite A] [AddCommGroup W] [Finite W]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) A] [Module (ZMod p) W] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) A + Module.finrank (ZMod p) W ≤ Module.finrank (ZMod p) V)
    (hm : 2 ≤ Module.finrank (ZMod p) W)
    (hsize : 4 ≤ Module.finrank (ZMod p) W ∨ 4 ≤ Module.finrank (ZMod p) V) :
    Nat.card (Submodule (ZMod p) A) * (p ^ Module.finrank (ZMod p) W + 1) ≤
      Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let m := Module.finrank F W
  change Module.finrank F A + m ≤ Module.finrank F V at hd
  change 2 ≤ m at hm
  change 4 ≤ m ∨ 4 ≤ Module.finrank F V at hsize
  by_cases hm₄ : 4 ≤ m
  · have hs := prime_pow_finrank_add_one_le_card_submodules (V := W) (p := p) hm₄
    let j (z : Submodule F A × Submodule F W) : Submodule F (A × W) := z.1.prod z.2
    have hj : Function.Injective j := by
      intro x y he
      apply Prod.ext
      · ext v
        have h := SetLike.ext_iff.mp he (v, (0 : W))
        change (v ∈ x.1 ∧ (0 : W) ∈ x.2) ↔ (v ∈ y.1 ∧ (0 : W) ∈ y.2) at h
        simpa only [Submodule.zero_mem, and_true] using h
      · ext v
        have h := SetLike.ext_iff.mp he ((0 : A), v)
        change ((0 : A) ∈ x.1 ∧ v ∈ x.2) ↔ ((0 : A) ∈ y.1 ∧ v ∈ y.2) at h
        simpa only [Submodule.zero_mem, true_and] using h
    have hg : Module.finrank F (A × W) ≤ Module.finrank F V := by
      rwa [Module.finrank_prod]
    exact (Nat.mul_le_mul_left _ hs).trans ((Nat.card_prod _ _).symm.trans_le
      ((Nat.card_le_card_of_injective j hj).trans (card_submodule_le_of_finrank_le hg)))
  · have hd₄ := hsize.resolve_left hm₄
    by_cases ha : 2 ≤ Module.finrank F A
    · rcases (show m = 2 ∨ m = 3 by omega) with he | he
      · have hk : Module.finrank F ((A × F) × F) ≤ Module.finrank F V := by
          rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
          change Module.finrank F A + m ≤ Module.finrank F V at hd
          omega
        rw [show Module.finrank F W = 2 from he]
        exact (card_submodule_mul_pow_two_add_one_le_prod_two ha).trans
          (card_submodule_le_of_finrank_le hk)
      · have hk : Module.finrank F (((A × F) × F) × F) ≤ Module.finrank F V := by
          rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
          change Module.finrank F A + m ≤ Module.finrank F V at hd
          omega
        rw [show Module.finrank F W = 3 from he]
        exact (card_submodule_mul_pow_three_add_one_le_prod_three ha).trans
          (card_submodule_le_of_finrank_le hk)
    · have hsmall := card_submodule_le_two_of_finrank_le_one (p := p) (V := A) (show Module.finrank F A ≤ 1 by omega)
      have hg := two_graph_ranks_add_two_le_card_submodules (V := V) (p := p) (k := 1) (l := 2)
        (by decide) (by decide) (show 2 < Module.finrank F V by omega)
      rw [one_mul] at hg
      have hp₀ := (Fact.out : p.Prime).pos
      have h₁ : p ^ m ≤ p ^ (Module.finrank F V - 1) := Nat.pow_le_pow_right hp₀ (by omega)
      have h₂ : p ^ m ≤ p ^ (2 * (Module.finrank F V - 2)) := Nat.pow_le_pow_right hp₀ (by omega)
      calc
        _ ≤ 2 * (p ^ m + 1) := Nat.mul_le_mul_right _ hsmall
        _ = p ^ m + p ^ m + 2 := by ring
        _ ≤ _ := (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _).trans hg

set_option maxHeartbeats 1500000 in
/-- A coprime projection with irreducible moving space fits the central
coefficient model when its fixed and moving weight fits. -/
theorem split_coprime_projection_fiber_le_of_irreducible_moving_space_of_weight_bound
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y J : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) [Fintype (⊤ : Subgroup J)] {weightBound : ℕ}
    (hweight :
      let τ := saturatedProjectionAction ρ L J
      let A := linear_fixed_submodule (⊤ : Subgroup J) τ
      let m := Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup J) τ).ker
      Nat.card (Submodule (ZMod p) A) * (p ^ m + 1) ≤ weightBound)
    (hirr :
      let M := invariantSpan (ρ.comp J.subtype) L
      let τ := saturatedProjectionAction ρ L J
      let W := (subgroup_average (⊤ : Subgroup J) τ).ker
      ∀ D : Submodule (ZMod p) (V ⧸ M), D ≤ W → (∀ g, ∀ v ∈ D, τ g v ∈ D) → D = ⊥ ∨ D = W) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      weightBound := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule ⊤ τ
  let I := {D : Submodule F (V ⧸ M) // D ≤ W ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}
  let Z := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype Z := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  let m := Module.finrank F W
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hr := top_card_cast_ne_zero_of_coprime (hc.coprime_dvd_right hdiv)
  let weight (D : I) := if D.val = ⊥ then p ^ m else p ^ (m - Module.finrank F D.val)
  have hzero (z : Z) (hz : z.val.val.2.map M.mkQ ⊓ W = ⊥) :
      splitCoordinateMultiplicity Y ρ L z.val ≤ p ^ m := by
    rcases z with ⟨⟨⟨J', D⟩, hD⟩, hj⟩
    change J' = J at hj
    subst J'
    have he := splitCoordinateMultiplicity_le_saturated_moving_codim_power_of_coprime_order
      hc Y ρ L (⟨(J, D), hD⟩ : SplitIntervalCoordinates Y ρ L)
    change _ ≤ p ^ (m - Module.finrank F (D.map M.mkQ ⊓ W : Submodule F (V ⧸ M))) at he
    change D.map M.mkQ ⊓ W = ⊥ at hz
    rwa [hz, finrank_bot, Nat.sub_zero] at he
  have hs : (∑ z : Z, splitCoordinateMultiplicity Y ρ L z.val) ≤
      Nat.card (Submodule F A) * ∑ D : I, weight D :=
    split_projection_coordinate_sum_le_of_coprime_moving_weights hc Y ρ L J m rfl (p ^ m) hzero
  let f (D : I) : Bool := decide (D.val = ⊥)
  have hf : Function.Injective f := by
    intro D E he
    have h := decide_eq_decide.mp he
    rcases hirr D.val D.property.1 D.property.2 with hd | hd <;>
      rcases hirr E.val E.property.1 E.property.2 with he' | he'
    · exact Subtype.ext (hd.trans he'.symm)
    · exact Subtype.ext (hd.trans (h.mp hd).symm)
    · exact Subtype.ext ((h.mpr he').trans he'.symm)
    · exact Subtype.ext (hd.trans he'.symm)
  let w (b : Bool) := if b then p ^ m else 1
  have hw (D : I) : weight D = w (f D) := by
    by_cases h : D.val = ⊥
    · simp [weight, w, f, h]
    · have hDW := (hirr D.val D.property.1 D.property.2).resolve_left h
      simp only [weight, w, f, h, if_false, decide_false, Bool.false_eq_true]
      rw [hDW, Nat.sub_self, pow_zero]
  have hsum : (∑ D : I, weight D) ≤ p ^ m + 1 := by
    calc
      _ = ∑ D : I, w (f D) := Finset.sum_congr rfl (fun D _ => hw D)
      _ = ∑ b ∈ Finset.univ.image f, w b := (Finset.sum_image hf.injOn).symm
      _ ≤ ∑ b : Bool, w b := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := by simp [w]
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L hL
    (coprime_relative_index_cast_ne_zero hc Y) J]
  exact hs.trans ((Nat.mul_le_mul_left _ hsum).trans hweight)

set_option maxHeartbeats 1500000 in
/-- A coprime projection with irreducible moving space fits the central
coefficient model in the indicated dimension ranges. -/
theorem split_coprime_projection_fiber_le_of_irreducible_moving_space
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y J : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) [Fintype (⊤ : Subgroup J)]
    (hm : 2 ≤ Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker)
    (hsize : 4 ≤ Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker ∨
      4 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hirr :
      let M := invariantSpan (ρ.comp J.subtype) L
      let τ := saturatedProjectionAction ρ L J
      let W := (subgroup_average (⊤ : Subgroup J) τ).ker
      ∀ D : Submodule (ZMod p) (V ⧸ M), D ≤ W → (∀ g, ∀ v ∈ D, τ g v ∈ D) → D = ⊥ ∨ D = W) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  apply split_coprime_projection_fiber_le_of_irreducible_moving_space_of_weight_bound
    hc Y J ρ L hL ?_ hirr
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule (⊤ : Subgroup J) τ
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hr := top_card_cast_ne_zero_of_coprime (hc.coprime_dvd_right hdiv)
  have hdim : Module.finrank F A + Module.finrank F W ≤ Module.finrank F (V ⧸ L) := by
    rw [Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)]
    exact LinearMap.finrank_le_finrank_of_surjective (f := L.mapQ M LinearMap.id (le_invariantSpan _ _))
      (fun x => by obtain ⟨v, rfl⟩ := M.mkQ_surjective x; exact ⟨L.mkQ v, rfl⟩)
  exact card_fixed_submodules_mul_irreducible_weight_le hdim hm hsize

/-- A zero saturated moving space gives the central bound in every relative dimension. -/
theorem split_coprime_projection_fiber_le_of_zero_moving_space
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y J : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) [Fintype (⊤ : Subgroup J)]
    (hW : (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker = ⊥) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  dsimp only
  let τ := saturatedProjectionAction ρ L J
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hr := top_card_cast_ne_zero_of_coprime (hc.coprime_dvd_right hdiv)
  rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L hL
    (coprime_relative_index_cast_ne_zero hc Y) J]
  apply split_inactive_projection_coordinate_sum_le
  have hh := (isCompl_fixed_averaging_kernel (⊤ : Subgroup J) τ hr).sup_eq_top
  change linear_fixed_submodule (⊤ : Subgroup J) τ ⊔ _ = ⊤ at hh
  rw [show (subgroup_average (⊤ : Subgroup J) τ).ker = ⊥ from hW, sup_bot_eq] at hh
  apply MonoidHom.ext
  intro g
  apply LinearEquiv.ext
  intro v
  exact (show v ∈ linear_fixed_submodule (⊤ : Subgroup J) τ from
    hh.symm ▸ (Submodule.mem_top : v ∈ ⊤)) g (Subgroup.mem_top g)

/-- A saturated moving space of rank at most three fits the central model
when the coefficient quotient has dimension at least four. -/
theorem split_coprime_projection_fiber_le_of_small_moving_space
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (Y J : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L)
    (hd : 4 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hsmall :
      let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
      Module.finrank (ZMod p)
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker ≤ 3) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  dsimp only
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hc' := hc.coprime_dvd_right hdiv
  have hu' := hu.coprime_dvd_left hdiv
  have hr := top_card_cast_ne_zero_of_coprime hc'
  by_cases hW : W = ⊥
  · exact split_coprime_projection_fiber_le_of_zero_moving_space hc Y J ρ L hL hW
  · have hWinv (g : J) (v : V ⧸ M) (hv : v ∈ W) : τ g v ∈ W := by
      change subgroup_average (⊤ : Subgroup J) τ (τ g v) = 0
      rw [← subgroup_average_commutes, show subgroup_average (⊤ : Subgroup J) τ v = 0 from hv, map_zero]
    have hn := finrank_invariant_moving_section_ne_one hc' hu' τ ⊥ W bot_le le_rfl
      (fun g v hv => by simpa only [Submodule.mem_bot, map_zero] using congrArg (τ g) hv) hWinv
    have hn₀ : 0 < Module.finrank F W :=
      Nat.pos_of_ne_zero (fun hz => hW (Submodule.finrank_eq_zero.mp hz))
    change Module.finrank F W - Module.finrank F (⊥ : Submodule F (V ⧸ M)) ≠ 1 at hn
    rw [finrank_bot, Nat.sub_zero] at hn
    exact split_coprime_projection_fiber_le_of_irreducible_moving_space hc Y J ρ L hL
      (by omega : 2 ≤ Module.finrank F W) (Or.inr hd)
      (fun D hDW hD => small_moving_invariant_submodule_eq_bot_or_top hc' hu' τ hsmall D hDW hD)

/-- If every relevant moving space has dimension at most three and
the projected group order is coprime to the field-unit order, all
fibers fit in the central model when the coefficient quotient is large. -/
theorem split_coprime_comparison_of_small_moving_spaces
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L)
    (hd : 4 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hsmall : ∀ J : Subgroup G, Y ≤ J →
      let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
      Module.finrank (ZMod p)
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker ≤ 3)
    (hi : Y.index = Nat.card T)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  apply split_total_comparison_of_uniform_projection_bounds Y ρ L hL hi he
  intro J
  change Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤ _
  by_cases hYJ : Y ≤ J
  swap
  · have hempty : IsEmpty {K : {K : Subgroup E // B ≤ K} //
        K.val.map SemidirectProduct.rightHom = J} := ⟨fun K =>
      hYJ (K.property ▸ (splitIntervalCoordinates Y ρ L hL K.val).property.1)⟩
    rw [Finite.card_eq_zero_iff.mpr hempty]
    exact Nat.zero_le _
  exact split_coprime_projection_fiber_le_of_small_moving_space hc hu Y J ρ L hL hd (hsmall J hYJ)

/-- A mixed prime-power projected product has a central comparison
in the small-moving-space range for orders without scalar characters. -/
theorem split_coprime_two_prime_power_comparison_of_small_moving_spaces
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T)))
    (hu : (Nat.card (U × T)).Coprime (p - 1)) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ X.prod Z, ∀ v ∈ L, ρ g v ∈ L)
    (hd : 4 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hsmall : ∀ J : Subgroup (U × T), X.prod Z ≤ J →
      let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
      Module.finrank (ZMod p)
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker ≤ 3) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L hL
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  have hco : X.index.Coprime Z.index := by
    rw [hi, hj]
    exact hqr.pow _ _
  obtain ⟨D, _, hcard, hcount⟩ := coprime_product_comparison X Z hco
    (prime_power (Fact.out : q.Prime) X hi) (prime_power (Fact.out : r.Prime) Z hj)
  let : Finite D := Nat.finite_of_card_ne_zero (hcard.symm ▸ (X.prod Z).index_ne_zero_of_finite)
  exact ⟨Multiplicative (V ⧸ L) × D, inferInstance,
    split_coprime_comparison_of_small_moving_spaces hc hu (X.prod Z) ρ L hL hd hsmall hcard.symm hcount⟩

/-- Lift the central comparison for small moving spaces back to the
original extension using a coprime transitive subgroup. -/
theorem coprime_restricted_comparison_of_small_moving_spaces
    {G E V T : Type*} [Group G] [Finite G] [Group E] [Finite E] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P)) (hu : (Nat.card P).Coprime (p - 1))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ x ∈ B.map S.rightHom, t * x = g)
    (hi : ((B.map S.rightHom).subgroupOf P).index = Nat.card T)
    (he : Nat.card {J : Subgroup P // (B.map S.rightHom).subgroupOf P ≤ J} ≤ Nat.card (Subgroup T))
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      4 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hsmall :
      let Y := (B.map S.rightHom).subgroupOf P
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
      ∀ J : Subgroup P, Y ≤ J →
        let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
        Module.finrank (ZMod p)
          (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker ≤ 3) :
    let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let Y := (B.map S.rightHom).subgroupOf P
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let A := Multiplicative V ⋊[linearActionMulAut ρ] P
  let : Finite A := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, f, _⟩ := coprime_restricted_linear_interval S B P hc ht
  obtain ⟨hcard, hcount⟩ := split_coprime_comparison_of_small_moving_spaces hc hu Y ρ L hL hd hsmall hi he
  exact ⟨hcard.trans hidx, (Finite.card_le_of_embedding f).trans hcount⟩

end LeftToSolve.MO242299
