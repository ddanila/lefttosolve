import LargeCoprimeDegree

namespace LeftToSolve.MO242299

universe u

/-- Giving the quotient one horizontal coordinate realizes all its
codimension weights by graphs. -/
theorem sum_codimension_weights_le_of_extra_dimension {W V : Type*}
    [AddCommGroup W] [Finite W] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) W] [Module (ZMod p) V]
    [Fintype (Submodule (ZMod p) W)]
    (hd : Module.finrank (ZMod p) W < Module.finrank (ZMod p) V) :
    (∑ Q : Submodule (ZMod p) W, p ^ (Module.finrank (ZMod p) W - Module.finrank (ZMod p) Q)) ≤
      Nat.card (Submodule (ZMod p) V) := by
  classical
  let F := ZMod p
  change Module.finrank F W < Module.finrank F V at hd
  let : Fintype (Submodule F F) := Fintype.ofFinite _
  have hdim : Module.finrank F (F × W) ≤ Module.finrank F V := by
    rw [Module.finrank_prod, Module.finrank_self]
    omega
  obtain ⟨i, hi⟩ := (finrank_le_iff_exists_linearMap (R := F) (M := F × W) (M' := V)).mp hdim
  refine le_trans ?_ ((sum_projection_graph_weights_le_card_submodule_prod (A := F) (W := W)).trans
    (Nat.card_le_card_of_injective (Submodule.map i) (Submodule.map_injective_of_injective hi)))
  let w (D : Submodule F F) := ∑ Q : Submodule F W,
    p ^ (Module.finrank F D * Module.finrank F (W ⧸ Q))
  have hs : w ⊤ ≤ ∑ D : Submodule F F, w D :=
    Finset.single_le_sum (fun D _ => Nat.zero_le (w D)) (Finset.mem_univ _)
  have heq : (∑ Q : Submodule F W, p ^ (Module.finrank F W - Module.finrank F Q)) = w ⊤ := by
    apply Finset.sum_congr rfl
    intro Q _
    have he := Q.finrank_quotient_add_finrank
    change Module.finrank F (W ⧸ Q) + Module.finrank F Q = Module.finrank F W at he
    change _ = p ^ (Module.finrank F (⊤ : Submodule F F) * Module.finrank F (W ⧸ Q))
    rw [finrank_top, Module.finrank_self, one_mul]
    congr 1
    omega
  exact heq.trans_le hs

/-- The saturated coefficient quotient bounds the fiber by its scalar
codimension weights, even when the original bottom intersection is not invariant. -/
theorem split_projection_fiber_le_of_saturated_codimension_weights {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (J : Subgroup G) [Fintype (Submodule (ZMod p) (V ⧸ invariantSpan (ρ.comp J.subtype) L))] :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let W := V ⧸ invariantSpan (ρ.comp J.subtype) L
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      ∑ D : Submodule (ZMod p) W, p ^ (Module.finrank (ZMod p) W - Module.finrank (ZMod p) D) := by
  classical
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let W := V ⧸ M
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Finite W := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype T := Fintype.ofFinite _
  have hMD (z : T) : M ≤ z.val.val.2 := by
    rcases z with ⟨⟨⟨J', D⟩, h⟩, he⟩
    change J' = J at he
    subst J'
    exact invariantSpan_le (ρ.comp J.subtype) h.2.1 (fun g => h.2.2 g.val g.property)
  let f (z : T) : Submodule F W := z.val.val.2.map M.mkQ
  let w (D : Submodule F W) := p ^ (Module.finrank F W - Module.finrank F D)
  have hf : Function.Injective f := by
    intro x y he
    have hh := M.comapMkQRelIso.symm.injective
      (a₁ := ⟨x.val.val.2, hMD x⟩) (a₂ := ⟨y.val.val.2, hMD y⟩) he
    exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm) (congrArg Subtype.val hh)))
  have hb (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ w (f z) := by
    let D := z.val.val.2
    let τ := quotientModuleAction (ρ.comp z.val.val.1.subtype) D
      (fun j => z.val.property.2.2 j.val j.property)
    let A := linear_fixed_submodule (Y.subgroupOf z.val.val.1) τ
    let U := (linear_fixed_submodule ⊤ τ).comap A.subtype
    let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
    let : Finite (W ⧸ f z) := Finite.of_surjective (f z).mkQ (f z).mkQ_surjective
    change Nat.card (A ⧸ U) ≤ _
    refine ((Nat.card_le_card_of_surjective U.mkQ U.mkQ_surjective).trans
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)).trans ?_
    have he := Submodule.quotientQuotientEquivQuotient M D (hMD z)
    rw [← Nat.card_congr he.toEquiv, Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
    have hd := (f z).finrank_quotient_add_finrank
    change Module.finrank F (W ⧸ f z) + Module.finrank F (f z) = Module.finrank F W at hd
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (show Module.finrank F (W ⧸ f z) ≤ Module.finrank F W - Module.finrank F (f z) by omega)
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
  calc
    _ ≤ ∑ z : T, w (f z) := Finset.sum_le_sum (fun z _ => hb z)
    _ = ∑ D ∈ Finset.univ.image f, w D := (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ D, w D := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- A projection outside the bottom stabilizer loses at least one
coefficient dimension, so its fiber fits the central subspace count. -/
theorem split_projection_fiber_le_of_nonstabilizing_projection {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (J : Subgroup G) (hJ : ¬ J ≤ linearSubspaceStabilizer ρ L) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype (Submodule F (V ⧸ M)) := Fintype.ofFinite _
  have hn : L ≠ M := by
    intro h
    apply hJ
    intro g hg
    have hstable (j : G) (hj : j ∈ J) (v : V) (hv : v ∈ L) : ρ j v ∈ L := by
      have hvM : v ∈ M := h ▸ hv
      have hmem : ρ j v ∈ M := invariantSpan_invariant (ρ.comp J.subtype) L ⟨j, hj⟩ v hvM
      exact h.symm ▸ hmem
    exact ⟨hstable g hg, hstable g⁻¹ (J.inv_mem hg)⟩
  have hr := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le_invariantSpan (ρ.comp J.subtype) L) hn)
  have hq : Module.finrank F (V ⧸ M) < Module.finrank F (V ⧸ L) := by
    have hM := M.finrank_quotient_add_finrank
    have hL' := L.finrank_quotient_add_finrank
    change Module.finrank F (V ⧸ M) + Module.finrank F M = _ at hM
    change Module.finrank F (V ⧸ L) + Module.finrank F L = _ at hL'
    change Module.finrank F L < Module.finrank F M at hr
    omega
  exact (split_projection_fiber_le_of_saturated_codimension_weights hc Y ρ L hL hi J).trans
    (sum_codimension_weights_le_of_extra_dimension hq)

/-- At order one, a proper bottom stabilizer supplies the scalar model comparison. -/
theorem split_prime_power_total_comparison_of_order_one_of_proper_stabilizer
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hm : orderOf (p : ZMod q) = 1)
    (hst : linearSubspaceStabilizer ρ L ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  exact split_prime_power_total_comparison_of_codimension_weights_and_proper_subgroup
    hc Y ρ L hL hi ψ hψ (linearSubspaceStabilizer ρ L)
    (fun y hy => ⟨hL y hy, hL y⁻¹ (Y.inv_mem hy)⟩) hst
    (split_projection_fiber_le_of_nonstabilizing_projection hc Y ρ L hL hi)

/-- The proper-stabilizer comparison lifts through a
Sylow restriction with the indicated stabilizer. -/
theorem coprime_prime_power_total_comparison_of_order_one_of_proper_stabilizer
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hm : orderOf (p : ZMod q) = 1) (P : Sylow q G)
    (hst :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      linearSubspaceStabilizer ρ L ≠ ⊤) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_of_order_one_of_proper_stabilizer
      hc Y ρ L hL hy hm hst
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

end LeftToSolve.MO242299
