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

open Classical in
/-- Each rank weight fits in the graph sum as soon as the vertical
space has two dimensions. The zero intersection covers the whole intersection too. -/
theorem card_submodule_mul_rank_weight_le_graph_sum {W : Type*}
    [AddCommGroup W] [Finite W] {p : ℕ} [Fact p.Prime] [Module (ZMod p) W]
    [Fintype (Submodule (ZMod p) W)] (hw : 2 ≤ Module.finrank (ZMod p) W)
    (t : ℕ) :
    Nat.card (Submodule (ZMod p) W) * p ^ t ≤
      ∑ Q : Submodule (ZMod p) W, p ^ (t * Module.finrank (ZMod p) (W ⧸ Q)) := by
  let F := ZMod p
  let P := Submodule F W
  let S : Finset P := (Finset.univ.erase ⊤).erase ⊥
  let w (Q : P) := p ^ (t * Module.finrank F (W ⧸ Q))
  change 2 ≤ Module.finrank F W at hw
  change Nat.card P * p ^ t ≤ ∑ Q : P, w Q
  by_cases ht : t = 0
  · subst t
    simp [w, Nat.card_eq_fintype_card]
  have hwpos : 0 < Module.finrank F W := by omega
  have htb : (⊤ : P) ≠ ⊥ := by
    intro he
    have hh := congrArg (fun Q : P => Module.finrank F Q) he
    rw [finrank_top, finrank_bot] at hh
    omega
  have hb : (⊥ : P) ∈ (Finset.univ : Finset P).erase ⊤ :=
    Finset.mem_erase.mpr ⟨htb.symm, Finset.mem_univ _⟩
  have he (f : P → ℕ) : (∑ Q : P, f Q) = f ⊤ + f ⊥ + ∑ Q ∈ S, f Q := by
    have h₁ := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (⊤ : P))
    have h₂ := Finset.add_sum_erase (Finset.univ.erase ⊤) f hb
    change f ⊥ + ∑ Q ∈ S, f Q = _ at h₂
    omega
  have hunit (Q : P) (hQ : Q ∈ S) : p ^ t ≤ w Q := by
    have htop : Q ≠ ⊤ := (Finset.mem_erase.mp (Finset.mem_erase.mp hQ).2).1
    have hdim := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (show Q ≤ ⊤ from le_top) htop)
    rw [finrank_top] at hdim
    have h := Q.finrank_quotient_add_finrank
    change Module.finrank F (W ⧸ Q) + Module.finrank F Q = Module.finrank F W at h
    change p ^ t ≤ p ^ (t * Module.finrank F (W ⧸ Q))
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (by have := Nat.mul_le_mul_left t (show 1 ≤ Module.finrank F (W ⧸ Q) by omega); simpa using this)
  have hdouble : 2 * p ^ t ≤ w ⊥ := by
    have hp := (Fact.out : p.Prime).two_le
    have hpt : 2 ≤ p ^ t := hp.trans (Nat.le_self_pow ht p)
    have hb' : Module.finrank F (W ⧸ (⊥ : P)) = Module.finrank F W := by
      have hh := (⊥ : P).finrank_quotient_add_finrank
      have hz : Module.finrank F (⊥ : P) = 0 := Submodule.finrank_eq_zero.mpr rfl
      rw [hz, add_zero] at hh
      exact hh
    change _ ≤ p ^ (t * Module.finrank F (W ⧸ (⊥ : P)))
    rw [hb']
    calc
      _ ≤ p ^ t * p ^ t := Nat.mul_le_mul_right _ hpt
      _ = p ^ (t * 2) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_left _ hw)
  calc
    _ = ∑ Q : P, p ^ t := by simp [Nat.card_eq_fintype_card]
    _ = p ^ t + p ^ t + ∑ Q ∈ S, p ^ t := he _
    _ ≤ w ⊤ + w ⊥ + ∑ Q ∈ S, w Q := Nat.add_le_add
      ((by simpa only [two_mul] using hdouble : p ^ t + p ^ t ≤ w ⊥).trans (Nat.le_add_left _ _))
      (Finset.sum_le_sum hunit)
    _ = _ := (he w).symm

open Classical in
/-- Dualize the horizontal subspaces to turn their codimension weights
into rank weights in the product graph count. -/
theorem card_submodule_mul_codimension_weights_le_of_moving_rank_ge_two {A W V : Type*}
    [AddCommGroup A] [Finite A] [AddCommGroup W] [Finite W] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) W] [Module (ZMod p) V]
    [Fintype (Submodule (ZMod p) A)] (hw : 2 ≤ Module.finrank (ZMod p) W)
    (hd : Module.finrank (ZMod p) A + Module.finrank (ZMod p) W ≤ Module.finrank (ZMod p) V) :
    Nat.card (Submodule (ZMod p) W) *
      (∑ D : Submodule (ZMod p) A, p ^ (Module.finrank (ZMod p) A - Module.finrank (ZMod p) D)) ≤
      Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let A' := Module.Dual F A
  let : Finite A' := Finite.of_injective (fun f : A' => (f : A → F)) DFunLike.coe_injective
  let : Fintype (Submodule F A') := Fintype.ofFinite _
  let : Fintype (Submodule F W) := Fintype.ofFinite _
  have hdim : Module.finrank F (A' × W) ≤ Module.finrank F V := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq]
    exact hd
  obtain ⟨i, hi⟩ := (finrank_le_iff_exists_linearMap (R := F) (M := A' × W) (M' := V)).mp hdim
  refine le_trans ?_ ((sum_projection_graph_weights_le_card_submodule_prod (A := A') (W := W)).trans
    (Nat.card_le_card_of_injective (Submodule.map i) (Submodule.map_injective_of_injective hi)))
  let f (D : Submodule F A) : Submodule F A' := D.dualAnnihilator
  have hf : Function.Injective f := fun D E he => Subspace.dualAnnihilator_inj.mp he
  let w (D : Submodule F A') := ∑ Q : Submodule F W,
    p ^ (Module.finrank F D * Module.finrank F (W ⧸ Q))
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ D : Submodule F A, w (f D) := by
      apply Finset.sum_le_sum
      intro D _
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq D
      change Module.finrank F D + Module.finrank F (f D) = Module.finrank F A at h
      rw [show Module.finrank F A - Module.finrank F D = Module.finrank F (f D) by omega]
      exact card_submodule_mul_rank_weight_le_graph_sum hw (Module.finrank F (f D))
    _ = ∑ D ∈ Finset.univ.image f, w D := (Finset.sum_image hf.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- A bottom moving at least two dimensions permits the central comparison
in every relative dimension. -/
theorem split_prime_power_total_comparison_of_invariant_moving_rank_ge_two {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hm : 2 ≤ Module.finrank (ZMod p)
      (subgroup_average Y (quotientModuleAction ρ L hL)).ker) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let W := (subgroup_average Y β).ker
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype (Submodule F A) := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc Y
  have hd : Module.finrank F A + Module.finrank F W = Module.finrank F Q :=
    Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel Y β hr)
  have hweight := card_submodule_mul_codimension_weights_le_of_moving_rank_ge_two hm hd.le
  obtain ⟨hcard, hcount⟩ := split_prime_power_total_comparison_of_projection_bounds
    Y ρ L (fun g _ => hL g) hi (fun J =>
      (split_projection_fiber_le_of_bottom_fixed_codimension_weights hG hc Y ρ L hL hi J).trans hweight)
  exact ⟨Multiplicative Q × Multiplicative (Fin a → ZMod q), inferInstance, hcard, hcount⟩


/-- Two bottom moving dimensions suffice for the exact-index comparison
after restricting the projection to a transitive Sylow subgroup. -/
theorem coprime_prime_power_total_comparison_of_invariant_moving_rank_ge_two
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q) (P : Sylow q G)
    (hstable :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hY :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
      let _ : Fintype Y := Fintype.ofFinite Y
      2 ≤ Module.finrank (ZMod p) (subgroup_average Y (quotientModuleAction ρ L hstable)).ker) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  let : Fintype Y := Fintype.ofFinite Y
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨_, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_of_invariant_moving_rank_ge_two P.isPGroup' hc Y ρ L hstable hy hY
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

open Classical in
/-- Both horizontal choices in a product with a line contribute:
the zero image gives the ordinary count and the full image gives the weights. -/
theorem sum_codimension_weights_add_card_le_of_extra_dimension {W V : Type*}
    [AddCommGroup W] [Finite W] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) W] [Module (ZMod p) V]
    [Fintype (Submodule (ZMod p) W)]
    (hd : Module.finrank (ZMod p) W < Module.finrank (ZMod p) V) :
    (∑ Q : Submodule (ZMod p) W, p ^ (Module.finrank (ZMod p) W - Module.finrank (ZMod p) Q)) +
      Nat.card (Submodule (ZMod p) W) ≤ Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let : Fintype (Submodule F F) := Fintype.ofFinite _
  change Module.finrank F W < Module.finrank F V at hd
  have hdim : Module.finrank F (F × W) ≤ Module.finrank F V := by
    rw [Module.finrank_prod, Module.finrank_self]
    omega
  obtain ⟨i, hi⟩ := (finrank_le_iff_exists_linearMap (R := F) (M := F × W) (M' := V)).mp hdim
  refine le_trans ?_ ((sum_projection_graph_weights_le_card_submodule_prod (A := F) (W := W)).trans
    (Nat.card_le_card_of_injective (Submodule.map i) (Submodule.map_injective_of_injective hi)))
  let w (D : Submodule F F) := ∑ Q : Submodule F W,
    p ^ (Module.finrank F D * Module.finrank F (W ⧸ Q))
  have hs : (∑ D ∈ ({⊤, ⊥} : Finset (Submodule F F)), w D) ≤ ∑ D : Submodule F F, w D :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have htb : (⊤ : Submodule F F) ≠ ⊥ := top_ne_bot
  have hnot : (⊤ : Submodule F F) ∉ ({⊥} : Finset (Submodule F F)) :=
    fun h => htb (Finset.mem_singleton.mp h)
  rw [Finset.sum_insert hnot, Finset.sum_singleton] at hs
  have htop : (∑ Q : Submodule F W, p ^ (Module.finrank F W - Module.finrank F Q)) = w ⊤ := by
    apply Finset.sum_congr rfl
    intro Q _
    have he := Q.finrank_quotient_add_finrank
    change Module.finrank F (W ⧸ Q) + Module.finrank F Q = Module.finrank F W at he
    change _ = p ^ (Module.finrank F (⊤ : Submodule F F) * Module.finrank F (W ⧸ Q))
    rw [finrank_top, Module.finrank_self, one_mul]
    congr 1
    omega
  have hbot : Nat.card (Submodule F W) = w ⊥ := by
    have hz : Module.finrank F (⊥ : Submodule F F) = 0 := Submodule.finrank_eq_zero.mpr rfl
    change Nat.card (Submodule F W) =
      ∑ Q : Submodule F W, p ^ (Module.finrank F (⊥ : Submodule F F) * Module.finrank F (W ⧸ Q))
    simp only [hz, zero_mul, pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    rfl
  change ((∑ Q : Submodule F W, _) + Nat.card (Submodule F W)) ≤ _
  rw [htop, hbot]
  exact hs

open Classical in
/-- A nonzero required intersection leaves one graph coordinate available
after passage to its quotient. -/
theorem sum_codimension_weights_above_nonzero_le_card {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (H : Submodule (ZMod p) V) (hH : H ≠ ⊥) [Fintype (Set.Ici H)] :
    (∑ D : Set.Ici H, p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) (D.val : Submodule (ZMod p) V))) ≤
      Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let Q := V ⧸ H
  let : Finite Q := Finite.of_surjective H.mkQ H.mkQ_surjective
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  let e : Submodule F Q ≃ Set.Ici H := H.comapMkQRelIso.toEquiv
  let w (D : Set.Ici H) := p ^ (Module.finrank F V - Module.finrank F (D.val : Submodule F V))
  have he (D : Submodule F Q) : w (e D) = p ^ (Module.finrank F Q - Module.finrank F D) := by
    let D' := (e D).val
    have hcard := (Submodule.quotientQuotientEquivQuotient H D' (e D).property).finrank_eq
    have hm : D'.map H.mkQ = D := H.comapMkQRelIso.symm_apply_apply D
    rw [hm] at hcard
    have hD := D.finrank_quotient_add_finrank
    have hD' := D'.finrank_quotient_add_finrank
    change Module.finrank F (Q ⧸ D) = Module.finrank F (V ⧸ D') at hcard
    change Module.finrank F (Q ⧸ D) + Module.finrank F D = Module.finrank F Q at hD
    change Module.finrank F (V ⧸ D') + Module.finrank F D' = Module.finrank F V at hD'
    change p ^ (Module.finrank F V - Module.finrank F D') = _
    congr 1
    omega
  change (∑ D : Set.Ici H, w D) ≤ _
  rw [← Equiv.sum_comp e w, Finset.sum_congr rfl (fun D _ => he D)]
  apply sum_codimension_weights_le_of_extra_dimension
  have hd := H.finrank_quotient_add_finrank
  have hp : 0 < Module.finrank F H := Nat.pos_of_ne_zero (fun he => hH (Submodule.finrank_eq_zero.mp he))
  change Module.finrank F Q + Module.finrank F H = Module.finrank F V at hd
  change Module.finrank F Q < Module.finrank F V
  omega

/-- If the moving line is moved by the projection, its invariant span
requires a nonzero intersection in the bottom-fixed hyperplane. -/
theorem nonzero_fixed_requirement_for_unstable_moving_line {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y J : Subgroup G) [Fintype Y]
    (hYJ : Y ≤ J) (ρ : G →* V ≃ₗ[ZMod p] V)
    (hn : ¬ ∀ g ∈ J, ∀ v ∈ linear_fixed_submodule Y ρ, ρ g v ∈ linear_fixed_submodule Y ρ) :
    let A := linear_fixed_submodule Y ρ
    let W := (subgroup_average Y ρ).ker
    ∃ H : Submodule (ZMod p) A, H ≠ ⊥ ∧
      ∀ D : Submodule (ZMod p) V, (∀ g ∈ J, ∀ v ∈ D, ρ g v ∈ D) →
        W ≤ D → H ≤ D.comap A.subtype := by
  let F := ZMod p
  let A := linear_fixed_submodule Y ρ
  let W := (subgroup_average Y ρ).ker
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ W
  let H : Submodule F A := M.comap A.subtype
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc Y
  have hWM : W ≤ M := le_invariantSpan σ W
  have hMne : M ≠ W := by
    intro he
    apply hn
    apply (projection_preserves_fixed_iff_preserves_moving hG hc Y J hYJ ρ).mpr
    intro j hj w hw
    have hm : ρ j w ∈ M := invariantSpan_invariant σ W ⟨j, hj⟩ w (hWM hw)
    change ρ j w ∈ W
    rwa [he] at hm
  have hMsplit : M = (M ⊓ A) ⊔ (M ⊓ W) := by
    have hh := (invariant_submodule_eq_fixed_sup_moving Y ρ hr M
      (fun j hj => invariantSpan_invariant σ W ⟨j, hYJ hj⟩)).1
    rwa [subgroup_average_range Y ρ hr] at hh
  have hH : H ≠ ⊥ := by
    intro hbot
    apply hMne
    have hh := congrArg (fun D : Submodule F A => D.map A.subtype) hbot
    change (M.comap A.subtype).map A.subtype = _ at hh
    rw [Submodule.map_comap_eq, Submodule.range_subtype, Submodule.map_bot, inf_comm] at hh
    simpa [hh, inf_eq_right.mpr hWM] using hMsplit
  exact ⟨H, hH, fun D hD hWD =>
    Submodule.comap_mono (invariantSpan_le σ hWD (fun j => hD j.val j.property))⟩

/-- The nonstabilizing fibers of a bottom moving line fit the central count. -/
theorem split_projection_fiber_le_of_unstable_bottom_fixed_hyperplane
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hw :
      let _ : Fintype Y := Fintype.ofFinite Y
      Module.finrank (ZMod p) (subgroup_average Y (quotientModuleAction ρ L hL)).ker = 1)
    (J : Subgroup G)
    (hn : ¬ J ≤ linearSubspaceStabilizer (quotientModuleAction ρ L hL)
      (linear_fixed_submodule Y (quotientModuleAction ρ L hL))) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Y := Fintype.ofFinite _
  let W := (subgroup_average Y β).ker
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Fintype T := Fintype.ofFinite _
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
  change (∑ z : T, splitCoordinateMultiplicity Y ρ L z.val) ≤ _
  by_cases hYJ : Y ≤ J
  swap
  · let : IsEmpty T := ⟨fun z => hYJ (z.property ▸ z.val.property.1)⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact Nat.zero_le _
  have hn' : ¬ ∀ g ∈ J, ∀ v ∈ A, β g v ∈ A := by
    intro h
    apply hn
    intro g hg
    exact ⟨h g hg, h g⁻¹ (J.inv_mem hg)⟩
  obtain ⟨H, hH, hfamily⟩ := nonzero_fixed_requirement_for_unstable_moving_line hG hc Y J hYJ β hn'
  obtain ⟨f, hf, hweight⟩ := exists_weighted_bottom_fixed_coordinate_embedding hG hc Y ρ L hL J
  let X (z : T) : Submodule F Q := z.val.val.2.map L.mkQ
  have hX (z : T) : ∀ g ∈ J, ∀ v ∈ X z, β g v ∈ X z := by
    intro g hg v hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_map.mpr ⟨ρ g u, z.val.property.2.2 g (z.property.symm ▸ hg) u hu, rfl⟩
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc Y
  have hc' := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel Y β hr)
  change Module.finrank F A + Module.finrank F W = Module.finrank F Q at hc'
  have hW : Module.finrank F W = 1 := hw
  have htop (z : T) (hz : W ≤ X z) : (f z).1 = ⊤ := by
    rw [(hweight z).1]
    exact top_unique fun w _ => hz w.property
  have hbot (z : T) (hz : ¬ W ≤ X z) : (f z).1 = ⊥ := by
    by_contra h
    have hpos : 0 < Module.finrank F (f z).1 :=
      Nat.pos_of_ne_zero (fun he => h (Submodule.finrank_eq_zero.mp he))
    have ht : (f z).1 = ⊤ := Submodule.eq_top_of_finrank_eq
      (by
        have hle : Module.finrank F (f z).1 ≤ Module.finrank F W := Submodule.finrank_le _
        change Module.finrank F (f z).1 = Module.finrank F W
        omega)
    rw [(hweight z).1] at ht
    change (X z).comap W.subtype = ⊤ at ht
    apply hz
    intro v hv
    have hm : (⟨v, hv⟩ : W) ∈ (X z).comap W.subtype := ht ▸ Submodule.mem_top
    exact hm
  have hhi (z : T) (hz : W ≤ X z) : H ≤ (f z).2 := by
    rw [(hweight z).1]
    exact hfamily (X z) (hX z) hz
  let I := Submodule F A
  let N := Set.Ici H
  let : Fintype I := Fintype.ofFinite _
  let : Fintype N := Fintype.ofFinite _
  let g (z : T) : I ⊕ N :=
    if hz : W ≤ X z then Sum.inr ⟨(f z).2, hhi z hz⟩
    else Sum.inl (f z).2
  have hg : Function.Injective g := by
    intro x y he
    by_cases hx : W ≤ X x <;> by_cases hy : W ≤ X y
    · simp only [g, dif_pos hx, dif_pos hy, Sum.inr.injEq] at he
      exact hf (Prod.ext ((htop x hx).trans (htop y hy).symm) (congrArg Subtype.val he))
    · simp [g, hx, hy] at he
    · simp [g, hx, hy] at he
    · simp only [g, dif_neg hx, dif_neg hy, Sum.inl.injEq] at he
      exact hf (Prod.ext ((hbot x hx).trans (hbot y hy).symm) he)
  let weight : I ⊕ N → ℕ := Sum.elim
    (fun D => p ^ (Module.finrank F A - Module.finrank F D))
    (fun D => p ^ (Module.finrank F A - Module.finrank F (D.val : Submodule F A)))
  have hb (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ weight (g z) := by
    have hh := (hweight z).2
    by_cases hz : W ≤ X z
    · simpa only [g, dif_pos hz, weight, Sum.elim_inr] using hh
    · simpa only [g, dif_neg hz, weight, Sum.elim_inl] using hh
  have hh := sum_codimension_weights_above_nonzero_le_card H hH
  have hcap := sum_codimension_weights_add_card_le_of_extra_dimension (W := A) (V := Q)
    (show Module.finrank F A < Module.finrank F Q by omega)
  calc
    _ ≤ ∑ z : T, weight (g z) := Finset.sum_le_sum (fun z _ => hb z)
    _ = ∑ z ∈ Finset.univ.image g, weight z := by rw [Finset.sum_image hg.injOn]
    _ ≤ ∑ z : I ⊕ N, weight z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := by
      rw [Fintype.sum_sum_type]
      exact (Nat.add_le_add_left hh _).trans hcap

/-- If the bottom-fixed hyperplane has a proper stabilizer, confine the
heavier fibers there and realize their weights in a scalar model. -/
theorem split_prime_power_total_comparison_of_proper_fixed_hyperplane_stabilizer
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hm : orderOf (p : ZMod q) = 1)
    (hw :
      let _ : Fintype Y := Fintype.ofFinite Y
      Module.finrank (ZMod p) (subgroup_average Y (quotientModuleAction ρ L hL)).ker = 1)
    (hproper : linearSubspaceStabilizer (quotientModuleAction ρ L hL)
      (linear_fixed_submodule Y (quotientModuleAction ρ L hL)) ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  have hYS : Y ≤ linearSubspaceStabilizer β A := by
    intro g hg
    exact ⟨fun v hv => (hv g hg).symm ▸ hv,
      fun v hv => (hv g⁻¹ (Y.inv_mem hg)).symm ▸ hv⟩
  exact split_prime_power_total_comparison_of_codimension_weights_and_proper_subgroup
    hc Y ρ L (fun g _ => hL g) hi ψ hψ _ hYS hproper
    (split_projection_fiber_le_of_unstable_bottom_fixed_hyperplane hG hc Y ρ L hL hi hw)

/-- Adjoining a central line pays for the line on which the bottom acts. -/
theorem split_prime_power_total_comparison_of_bottom_line_scalar
    {G V U : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    [AddCommGroup U] [Finite U] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    [Module (ZMod p) V] [Module (ZMod p) U]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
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
  let : Finite D := Nat.finite_of_card_ne_zero (by rw [hD', hi]; exact mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (pow_ne_zero _ (Fact.out : q.Prime).ne_zero))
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
    exact (split_interval_card_le_twice_plane_of_bottom_line_scalar hG hc Y ρ L hL hi e σ χ he y hy hχ).trans
      ((Nat.mul_le_mul_left 2 hcount).trans hprod)

/-- For an invariant bottom moving line, the comparison reduces to one
on the bottom-fixed hyperplane, with trivial projected bottom action. -/
theorem split_prime_power_total_comparison_of_bottom_moving_line
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hm : orderOf (p : ZMod q) = 1)
    (hw :
      let _ : Fintype Y := Fintype.ofFinite Y
      Module.finrank (ZMod p) (subgroup_average Y (quotientModuleAction ρ L hL)).ker = 1)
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
  by_cases hs : linearSubspaceStabilizer β A = ⊤
  swap
  · exact split_prime_power_total_comparison_of_proper_fixed_hyperplane_stabilizer hG hc Y ρ L hL hi hm hw hs
  have hA (g : G) : ∀ v ∈ A, β g v ∈ A :=
    (show g ∈ linearSubspaceStabilizer β A from hs ▸ Subgroup.mem_top g).1
  have hW (g : G) : ∀ v ∈ W, β g v ∈ W :=
    (projection_preserves_fixed_iff_preserves_moving hG hc Y ⊤ le_top β).mp
      (fun j _ => hA j) g (Subgroup.mem_top g)
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc Y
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
  exact split_prime_power_total_comparison_of_bottom_line_scalar
    hG hc Y ρ L hL hi e σ χ he (htrivial A σ hdlt hσY) y hσ hy

end LeftToSolve.MO242299
