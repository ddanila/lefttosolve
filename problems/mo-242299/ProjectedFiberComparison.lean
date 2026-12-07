import PrimeQuotientComparison

namespace LeftToSolve.MO242299

/-- The projection and kernel intersection of an overgroup of a split
bottom. A fiber is indexed by a projection containing the bottom and
an intersection stable under that projection. -/
abbrev SplitIntervalCoordinates {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) :=
  {z : Subgroup G × Submodule (ZMod p) V // Y ≤ z.1 ∧ L ≤ z.2 ∧
    ∀ j ∈ z.1, ∀ v ∈ z.2, ρ j v ∈ z.2}

/-- Read the two coordinates of an overgroup. -/
def splitIntervalCoordinates {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (K : {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) // splitCoordinateSubgroup Y ρ L hL ≤ K}) :
    SplitIntervalCoordinates Y ρ L := by
  refine ⟨(K.val.map SemidirectProduct.rightHom, splitKernelIntersection ρ K.val), ?_, ?_, ?_⟩
  · have h := Subgroup.map_mono (f := SemidirectProduct.rightHom) K.property
    rw [splitCoordinateSubgroup_map_right] at h
    exact h
  · exact fun _ hv => K.property ⟨hv, Y.one_mem⟩
  · exact splitKernelIntersection_invariant ρ K.val

/-- The fixed-space quotient computes the multiplicity of a coordinate
pair when the relative index of its projection is invertible. -/
noncomputable def splitCoordinateMultiplicity {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (z : SplitIntervalCoordinates Y ρ L) : ℕ :=
  let J := z.val.1
  let D := z.val.2
  let τ := quotientModuleAction (ρ.comp J.subtype) D (fun j => z.property.2.2 j.val j.property)
  let A := linear_fixed_submodule (Y.subgroupOf J) τ
  let U := (linear_fixed_submodule ⊤ τ).comap A.subtype
  Nat.card (A ⧸ U)

set_option maxHeartbeats 1300000 in
/-- Rewrite a fiber of the coordinate map as the associated fixed-space
quotient count. -/
theorem card_splitIntervalCoordinates_fiber {G V : Type*} [Group G] [Finite G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (z : SplitIntervalCoordinates Y ρ L) (hi : (Y.relIndex z.val.1 : ZMod p) ≠ 0) :
    Nat.card {K // splitIntervalCoordinates Y ρ L hL K = z} =
      splitCoordinateMultiplicity Y ρ L z := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let S := {K : Subgroup E // B ≤ K}
  let J := z.val.1
  let D := z.val.2
  let I := {K : Subgroup E // K.map SemidirectProduct.rightHom = J ∧
    (∀ y ∈ Y, SemidirectProduct.inr y ∈ K) ∧
    (∀ v : V, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K ↔ v ∈ D)}
  let f (K : {K : S // splitIntervalCoordinates Y ρ L hL K = z}) : I := by
    have hp : K.val.val.map SemidirectProduct.rightHom = J :=
      congrArg (fun z : SplitIntervalCoordinates Y ρ L => z.val.1) K.property
    have hd : splitKernelIntersection ρ K.val.val = D :=
      congrArg (fun z : SplitIntervalCoordinates Y ρ L => z.val.2) K.property
    exact ⟨K.val.val, hp, fun y hy => K.val.property ⟨L.zero_mem, hy⟩,
      fun v => (mem_splitKernelIntersection ρ K.val.val v).symm.trans (by rw [hd])⟩
  let g (K : I) : {K : S // splitIntervalCoordinates Y ρ L hL K = z} := by
    have hb : B ≤ K.val := by
      intro x hx
      rw [← SemidirectProduct.inl_left_mul_inr_right x]
      exact K.val.mul_mem ((K.property.2.2 _).mpr (z.property.2.1 hx.1)) (K.property.2.1 _ hx.2)
    refine ⟨⟨K.val, hb⟩, Subtype.ext (Prod.ext K.property.1 ?_)⟩
    change splitKernelIntersection ρ K.val = D
    exact Submodule.ext (fun v => (mem_splitKernelIntersection ρ K.val v).trans (K.property.2.2 v))
  let e : {K : S // splitIntervalCoordinates Y ρ L hL K = z} ≃ I :=
    ⟨f, g, fun _ => rfl, fun _ => rfl⟩
  exact (Nat.card_congr e).trans
    (card_split_projection_fiber Y J z.property.1 ρ D z.property.2.2 hi)

set_option maxHeartbeats 1300000 in
/-- The weighted interval count is the sum of the fixed-space quotient
counts, with each fiber weighted by its kernel and projection rank. -/
theorem splitInterval_weighted_sum {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    [Fintype (SplitIntervalCoordinates Y ρ L)]
    [Fintype {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) //
      splitCoordinateSubgroup Y ρ L hL ≤ K}]
    (hi : ∀ J : Subgroup G, Y ≤ J → (Y.relIndex J : ZMod p) ≠ 0) (w : ℕ → ℕ) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) =
      ∑ z : SplitIntervalCoordinates Y ρ L,
        splitCoordinateMultiplicity Y ρ L z *
          w (p ^ (Module.finrank (ZMod p) z.val.2 - Module.finrank (ZMod p) L) *
            Y.relIndex z.val.1) := by
  classical
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let S := {K : Subgroup E // B ≤ K}
  let I := SplitIntervalCoordinates Y ρ L
  let f := splitIntervalCoordinates Y ρ L hL
  let r (z : I) := p ^ (Module.finrank (ZMod p) z.val.2 - Module.finrank (ZMod p) L) *
    Y.relIndex z.val.1
  let g (K : S) := w (B.relIndex K.val)
  let : ∀ z : I, Fintype {K : S // f K = z} := fun _ => Fintype.ofFinite _
  change (∑ K : S, g K) = ∑ z : I, splitCoordinateMultiplicity Y ρ L z * w (r z)
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv f) g, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  have hr (K : {K : S // f K = z}) : B.relIndex K.val.val = r z := by
    have hJ : K.val.val.map SemidirectProduct.rightHom = z.val.1 :=
      congrArg (fun z : I => z.val.1) K.property
    have hD : splitKernelIntersection ρ K.val.val = z.val.2 :=
      congrArg (fun z : I => z.val.2) K.property
    rw [splitSubgroup_relIndex ρ _ _ K.val.property, splitCoordinateSubgroup_kernelIntersection,
      splitCoordinateSubgroup_map_right, hJ, hD]
  change (∑ K : {K : S // f K = z}, w (B.relIndex K.val.val)) =
    splitCoordinateMultiplicity Y ρ L z * w (r z)
  simp_rw [hr]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    card_splitIntervalCoordinates_fiber Y ρ L hL z (hi z.val.1 z.property.1)]
  simp only [Nat.cast_id]

/-- In a coprime prime-power projected interval, every relative index
occurring in the fiber count is invertible. -/
theorem relIndex_cast_ne_zero_of_coprime_prime_power {G : Type*} [Group G]
    {p q a : ℕ} [Fact p.Prime] (Y : Subgroup G) (hi : Y.index = q ^ a) (hc : p.Coprime q)
    (J : Subgroup G) (hYJ : Y ≤ J) : (Y.relIndex J : ZMod p) ≠ 0 := by
  intro h
  have hp : p.Prime := Fact.out
  have hdiv : p ∣ Y.relIndex J := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hpow : Y.relIndex J ∣ q ^ a := hi ▸ Subgroup.relIndex_dvd_index_of_le hYJ
  exact (hp.coprime_iff_not_dvd.mp hc) (hp.dvd_of_dvd_pow (hdiv.trans hpow))

set_option maxHeartbeats 1300000 in
/-- Sylow restriction gives a weighted upper bound for the original
interval by the exact coordinate sum for the canonical linear action. -/
theorem coprime_prime_power_interval_weighted_le_coordinate_sum {G E V : Type*}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q) (P : Sylow q G) (w : ℕ → ℕ) :
    let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
    let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
    let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
    ∀ [Fintype (SplitIntervalCoordinates Y ρ L)],
      (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
        ∑ z : SplitIntervalCoordinates Y ρ L,
          splitCoordinateMultiplicity Y ρ L z *
            w (p ^ (Module.finrank (ZMod p) z.val.2 - Module.finrank (ZMod p) L) *
              Y.relIndex z.val.1) := by
  classical
  dsimp only
  intro inst
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  let : Fintype (SplitIntervalCoordinates Y ρ L) := inst
  let D := Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)
  let : Finite D := Finite.of_equiv (Multiplicative V × (P : Subgroup G)) SemidirectProduct.equivProd.symm
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  obtain ⟨hL, _, e, he⟩ := sylow_restricted_linear_interval S B hi hc P
  let C := splitCoordinateSubgroup Y ρ L hL
  let A := {K : Subgroup E // B ≤ K}
  let T := {K : Subgroup D // C ≤ K}
  let : Fintype T := Fintype.ofFinite _
  let f (K : T) := w (C.relIndex K.val)
  have heq : (∑ K : A, w (B.relIndex K.val)) = ∑ K ∈ Finset.univ.map e, f K := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun K _ => (congrArg w (he K)).symm
  rw [heq]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq
    (splitInterval_weighted_sum Y ρ L hL
      (relIndex_cast_ne_zero_of_coprime_prime_power Y hy hc) w)

/-- Minimal transitivity forces the projected group itself to be a
prime-power group whenever the projected bottom index is a prime power. -/
theorem projected_pgroup_of_minimally_transitive {E G : Type*}
    [Group E] [Group G] [Finite G] {q a : ℕ} [Fact q.Prime]
    (f : E →* G) (hf : Function.Surjective f) (B : Subgroup E)
    (hi : (B.map f).index = q ^ a)
    (hmin : ∀ T : Subgroup E, (∀ x : E, ∃ t ∈ T, ∃ b ∈ B, t * b = x) → T = ⊤) :
    IsPGroup q G := by
  let P : Sylow q G := Classical.choice inferInstance
  have ht := hmin ((P : Subgroup G).comap f) (sylow_preimage_transitive f B hi P)
  apply P.isPGroup'.of_surjective (P : Subgroup G).subtype
  intro g
  obtain ⟨x, rfl⟩ := hf g
  have hx : x ∈ (P : Subgroup G).comap f := ht.symm ▸ Subgroup.mem_top x
  exact ⟨⟨f x, hx⟩, rfl⟩

set_option maxHeartbeats 1500000 in
/-- For a minimally transitive coprime extension, the weighted coordinate
formula is exact in the original group. -/
theorem minimally_transitive_coprime_prime_power_weighted_sum {G E V : Type*}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hmin : ∀ T : Subgroup E, (∀ x : E, ∃ t ∈ T, ∃ b ∈ B, t * b = x) → T = ⊤)
    (w : ℕ → ℕ) :
    let Y := B.map S.rightHom
    let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
    let ρ := linearizePrimeModuleAction p (quotientConjAction S)
    ∀ [Fintype (SplitIntervalCoordinates Y ρ L)],
      (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) =
        ∑ z : SplitIntervalCoordinates Y ρ L,
          splitCoordinateMultiplicity Y ρ L z *
            w (p ^ (Module.finrank (ZMod p) z.val.2 - Module.finrank (ZMod p) L) *
              Y.relIndex z.val.1) := by
  classical
  dsimp only
  intro inst
  let Y := B.map S.rightHom
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p (quotientConjAction S)
  let : Fintype (SplitIntervalCoordinates Y ρ L) := inst
  let D := Multiplicative V ⋊[linearActionMulAut ρ] G
  let : Finite D := Finite.of_equiv (Multiplicative V × G) SemidirectProduct.equivProd.symm
  have hG := projected_pgroup_of_minimally_transitive S.rightHom S.rightHom_surjective B hi hmin
  let : Fintype V := Fintype.ofFinite V
  have hV : Nat.card (Multiplicative V) = p ^ Module.finrank (ZMod p) V := by
    change Nat.card V = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hcp : q.Coprime (Nat.card (Multiplicative V)) := hV.symm ▸ hc.symm.pow_right _
  obtain ⟨s, hs⟩ := prime_power_extension_splits_over_bottom S B hG hcp
  have hact : s.conjAct = quotientConjAction S := by
    ext g n
    have hh : quotientConjAction S (S.rightHom (s g)) = S.conjAct (s g) := by
      unfold quotientConjAction
      exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ (s g)
    rw [s.rightHom_splitting g] at hh
    exact DFunLike.congr_fun hh.symm n
  let c : (Multiplicative V ⋊[s.conjAct] G) ≃* D :=
    SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) (fun g => by
      rw [show linearActionMulAut ρ = _ from linearActionMulAut_linearizePrimeModuleAction p _, hact]
      ext x
      rfl)
  let e := s.semidirectProductMulEquiv.symm.trans c
  let C := B.map e.toMonoidHom
  have hm (x : D) : x ∈ C ↔ Multiplicative.toAdd x.left ∈ L ∧ x.right ∈ Y := by
    change x ∈ B.map e.toMonoidHom ↔ _
    rw [Subgroup.map_equiv_eq_comap_symm' e B]
    change c.symm x ∈ B.comap s.semidirectProductMulEquiv.toMonoidHom ↔ _
    have hh : B.map s.semidirectProductMulEquiv.symm.toMonoidHom =
        B.comap s.semidirectProductMulEquiv.toMonoidHom :=
      Subgroup.map_equiv_eq_comap_symm' s.semidirectProductMulEquiv.symm B
    rw [← hh]
    exact split_bottom_coordinate_membership S s B hs (c.symm x)
  have hy : C.map SemidirectProduct.rightHom = Y := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ((hm x).mp hx).2
    · intro hy
      exact ⟨SemidirectProduct.inr y, (hm _).mpr ⟨L.zero_mem, hy⟩, rfl⟩
  have hl : splitKernelIntersection ρ C = L := by
    ext v
    rw [mem_splitKernelIntersection, hm]
    exact ⟨fun h => h.1, fun h => ⟨h, Y.one_mem⟩⟩
  have hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L := by
    rw [← hl]
    intro y hy'
    exact splitKernelIntersection_invariant ρ C y (hy.symm ▸ hy')
  have hC : C = splitCoordinateSubgroup Y ρ L hL := SetLike.ext hm
  let T := {K : Subgroup D // splitCoordinateSubgroup Y ρ L hL ≤ K}
  let : Fintype T := Fintype.ofFinite _
  let f : {K : Subgroup E // B ≤ K} ≃ T :=
    e.mapSubgroup.toEquiv.subtypeEquiv (fun K => by
      rw [← hC]
      exact e.mapSubgroup.le_iff_le.symm)
  have he (K : {K : Subgroup E // B ≤ K}) :
      (splitCoordinateSubgroup Y ρ L hL).relIndex (f K).val = B.relIndex K.val := by
    calc
      _ = C.relIndex (f K).val := congrArg (fun J : Subgroup D => J.relIndex (f K).val) hC.symm
      _ = B.relIndex K.val := Subgroup.relIndex_map_map_of_injective B K.val e.injective
  calc
    _ = ∑ K : {K : Subgroup E // B ≤ K}, w ((splitCoordinateSubgroup Y ρ L hL).relIndex (f K).val) :=
      Finset.sum_congr rfl fun K _ => (congrArg w (he K)).symm
    _ = ∑ K : T, w ((splitCoordinateSubgroup Y ρ L hL).relIndex K.val) :=
      Equiv.sum_comp f (fun K : T => w ((splitCoordinateSubgroup Y ρ L hL).relIndex K.val))
    _ = _ := splitInterval_weighted_sum Y ρ L hL
      (relIndex_cast_ne_zero_of_coprime_prime_power Y hi hc) w

/-- A subspace preserved by an idempotent map splits into its
intersections with the range and kernel. -/
theorem finrank_preserved_idempotent {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (f : V →ₗ[F] V) (hf : ∀ x, f (f x) = f x)
    (D : Submodule F V) (hD : ∀ v ∈ D, f v ∈ D) :
    Module.finrank F D = Module.finrank F ↥(D ⊓ f.range) + Module.finrank F ↥(D ⊓ f.ker) := by
  have he : D = (D ⊓ f.range) ⊔ (D ⊓ f.ker) := by
    apply le_antisymm _ (sup_le inf_le_left inf_le_left)
    intro x hx
    refine Submodule.mem_sup.mpr ⟨f x, ⟨hD x hx, ⟨x, rfl⟩⟩, x - f x, ⟨D.sub_mem hx (hD x hx), ?_⟩, ?_⟩
    · change f (x - f x) = 0
      rw [map_sub, hf, sub_self]
    · rw [add_comm, sub_add_cancel]
  have hd : Disjoint f.range f.ker := by
    rw [disjoint_iff_inf_le]
    rintro x ⟨⟨z, rfl⟩, hz⟩
    exact (Submodule.mem_bot F).mpr ((hf z).symm.trans hz)
  have hc := Submodule.finrank_sup_add_finrank_inf_eq (D ⊓ f.range) (D ⊓ f.ker)
  rw [(hd.mono inf_le_right inf_le_right).eq_bot, finrank_bot, add_zero, ← he] at hc
  exact hc

private theorem finrank_comap_subtype_inf {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (D A : Submodule F V) :
    Module.finrank F (D.comap A.subtype) = Module.finrank F ↥(D ⊓ A) := by
  have he := (Submodule.comapSubtypeEquivOfLe (show D ⊓ A ≤ A from inf_le_right)).finrank_eq
  rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq] at he
  exact he

/-- Compute the relative fixed-space quotient dimension in the original
coefficient space. No normality of the bottom is needed: the subspace
fixed by the entire projection lies in the bottom-fixed subspace. -/
theorem relative_fixed_quotient_finrank {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (Y : Subgroup G) [Fintype Y] [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[F] V) (hy : (Fintype.card Y : F) ≠ 0)
    (hg : (Fintype.card (⊤ : Subgroup G) : F) ≠ 0)
    (D : Submodule F V) (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    let τ := quotientModuleAction ρ D hD
    let A := linear_fixed_submodule Y τ
    let U := (linear_fixed_submodule ⊤ τ).comap A.subtype
    let R := linear_fixed_submodule Y ρ ⊓ (subgroup_average ⊤ ρ).ker
    Module.finrank F (A ⧸ U) =
      Module.finrank F R - Module.finrank F ↥(D ⊓ R) := by
  let τ := quotientModuleAction ρ D hD
  let A := linear_fixed_submodule Y τ
  let B := linear_fixed_submodule ⊤ τ
  let U := B.comap A.subtype
  let S := linear_fixed_submodule Y ρ
  let T := linear_fixed_submodule ⊤ ρ
  let f := subgroup_average (⊤ : Subgroup G) ρ
  let R := S ⊓ f.ker
  have hTS : T ≤ S := fun _ h g _ => h g (Subgroup.mem_top g)
  have hBA : B ≤ A := fun _ h g _ => h g (Subgroup.mem_top g)
  have hf (v : V) : f (f v) = f v :=
    subgroup_average_eq_self_of_fixed _ ρ hg _ (subgroup_average_fixed _ ρ v)
  have hfr : f.range = T := subgroup_average_range ⊤ ρ hg
  have hfS (v : V) (_ : v ∈ S) : f v ∈ S := hTS (hfr ▸ ⟨v, rfl⟩)
  have hfD (v : V) (hv : v ∈ D ⊓ S) : f v ∈ D ⊓ S :=
    ⟨subgroup_average_mem _ ρ D (fun g _ => hD g) hv.1, hfS v hv.2⟩
  have hs := finrank_preserved_idempotent f hf S hfS
  have hd := finrank_preserved_idempotent f hf (D ⊓ S) hfD
  rw [hfr, inf_eq_right.mpr hTS] at hs
  rw [hfr, inf_assoc, inf_eq_right.mpr hTS, inf_assoc] at hd
  have hA : Module.finrank F A + Module.finrank F ↥(D ⊓ S) = Module.finrank F S := by
    rw [← (fixedQuotientEquiv Y ρ hy D hD).finrank_eq, ← finrank_comap_subtype_inf]
    exact (D.comap S.subtype).finrank_quotient_add_finrank
  have hB : Module.finrank F B + Module.finrank F ↥(D ⊓ T) = Module.finrank F T := by
    rw [← (fixedQuotientEquiv ⊤ ρ hg D hD).finrank_eq, ← finrank_comap_subtype_inf]
    exact (D.comap T.subtype).finrank_quotient_add_finrank
  have hU : Module.finrank F U = Module.finrank F B :=
    (finrank_comap_subtype_inf B A).trans (congrArg (fun D : Submodule F (V ⧸ D) => Module.finrank F D)
      (inf_eq_left.mpr hBA))
  have hQ := U.finrank_quotient_add_finrank
  rw [hU] at hQ
  change Module.finrank F S = Module.finrank F T + Module.finrank F R at hs
  change Module.finrank F ↥(D ⊓ S) = Module.finrank F ↥(D ⊓ T) + Module.finrank F ↥(D ⊓ R) at hd
  change Module.finrank F (A ⧸ U) + Module.finrank F B = Module.finrank F A at hQ
  change Module.finrank F (A ⧸ U) = Module.finrank F R - Module.finrank F ↥(D ⊓ R)
  omega

/-- Averaging over a subgroup is unchanged by applying one of its
elements before averaging. -/
theorem subgroup_average_apply_action {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (J : Subgroup G) [Fintype J]
    (ρ : G →* V ≃ₗ[F] V) (x : J) (v : V) :
    subgroup_average J ρ (ρ x.val v) = subgroup_average J ρ v := by
  classical
  rw [subgroup_average_apply, subgroup_average_apply]
  apply congrArg ((Fintype.card J : F)⁻¹ • ·)
  simp_rw [← LinearEquiv.mul_apply, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulRight x) (fun y : J => ρ y.val v)

/-- Kernels of the averaging maps grow along subgroup inclusions,
without requiring normality. -/
theorem subgroup_average_ker_mono {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (J K : Subgroup G) [Fintype J] [Fintype K]
    (ρ : G →* V ≃ₗ[F] V) (hJK : J ≤ K)
    (hj : (Fintype.card J : F) ≠ 0) :
    (subgroup_average J ρ).ker ≤ (subgroup_average K ρ).ker := by
  classical
  intro v hv
  change subgroup_average J ρ v = 0 at hv
  change subgroup_average K ρ v = 0
  have hc : subgroup_average K ρ (subgroup_average J ρ v) = subgroup_average K ρ v := by
    conv_lhs => rw [subgroup_average_apply J ρ]
    rw [map_smul, map_sum]
    have h (x : J) : subgroup_average K ρ (ρ x.val v) = subgroup_average K ρ v :=
      subgroup_average_apply_action K ρ ⟨x.val, hJK x.property⟩ v
    simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F,
      smul_smul, inv_mul_cancel₀ hj, one_smul]
  rw [hv, map_zero] at hc
  exact hc.symm

/-- The subspace fixed by a subgroup can be computed inside any
containing subgroup using the restricted action. -/
theorem linear_fixed_submodule_restrict {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y J : Subgroup G) (hYJ : Y ≤ J)
    (ρ : G →* V ≃ₗ[F] V) :
    linear_fixed_submodule (Y.subgroupOf J) (ρ.comp J.subtype) = linear_fixed_submodule Y ρ := by
  ext v
  constructor
  · intro h y hy
    exact h ⟨y, hYJ hy⟩ hy
  · intro h y hy
    exact h y.val hy

/-- Averaging over the ambient group of a restricted action is the
original average over that subgroup. -/
theorem subgroup_average_restrict_top {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (J : Subgroup G) [Fintype J] [Fintype (⊤ : Subgroup J)]
    (ρ : G →* V ≃ₗ[F] V) :
    subgroup_average (⊤ : Subgroup J) (ρ.comp J.subtype) = subgroup_average J ρ := by
  classical
  ext v
  rw [subgroup_average_apply, subgroup_average_apply,
    Fintype.card_congr (Subgroup.topEquiv (G := J)).toEquiv]
  apply congrArg ((Fintype.card J : F)⁻¹ • ·)
  exact Equiv.sum_comp (Subgroup.topEquiv (G := J)).toEquiv (fun j : J => ρ j.val v)

set_option maxHeartbeats 1300000 in
/-- Each multiplicity is a prime power whose exponent is the dimension
of the projection-dependent subspace lost in the kernel intersection. -/
theorem splitCoordinateMultiplicity_eq_pow {G V : Type*} [Group G]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) [Fintype Y] (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (z : SplitIntervalCoordinates Y ρ L) [Fintype z.val.1]
    (hy : (Fintype.card Y : ZMod p) ≠ 0) (hj : (Fintype.card z.val.1 : ZMod p) ≠ 0) :
    let R := linear_fixed_submodule Y ρ ⊓ (subgroup_average z.val.1 ρ).ker
    splitCoordinateMultiplicity Y ρ L z =
      p ^ (Module.finrank (ZMod p) R - Module.finrank (ZMod p) ↥(z.val.2 ⊓ R)) := by
  let F := ZMod p
  let J := z.val.1
  let D := z.val.2
  let Y' := Y.subgroupOf J
  let σ := ρ.comp J.subtype
  let hD (j : J) := z.property.2.2 j.val j.property
  let τ := quotientModuleAction σ D hD
  let A := linear_fixed_submodule Y' τ
  let U := (linear_fixed_submodule ⊤ τ).comap A.subtype
  let : Fintype Y' := Fintype.ofFinite Y'
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
  let : Finite (A ⧸ U) := Finite.of_surjective U.mkQ U.mkQ_surjective
  let : Fintype (A ⧸ U) := Fintype.ofFinite _
  have hy' : (Fintype.card Y' : F) ≠ 0 := by
    rw [Fintype.card_congr (Subgroup.subgroupOfEquivOfLe z.property.1).toEquiv]
    exact hy
  have hj' : (Fintype.card (⊤ : Subgroup J) : F) ≠ 0 := by
    rw [Fintype.card_congr (Subgroup.topEquiv (G := J)).toEquiv]
    exact hj
  have h := relative_fixed_quotient_finrank Y' σ hy' hj' D hD
  dsimp only at h
  rw [show linear_fixed_submodule Y' σ = linear_fixed_submodule Y ρ from
    linear_fixed_submodule_restrict Y J z.property.1 ρ, subgroup_average_restrict_top] at h
  change Nat.card (A ⧸ U) = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  exact congrArg (p ^ ·) h

/-- The dimension of a subspace modulo its intersection with the
quotient kernel is the dimension of its image in the quotient. -/
theorem finrank_map_mkQ_eq_sub_inf {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (R D : Submodule F V) :
    Module.finrank F (R.map D.mkQ) = Module.finrank F R - Module.finrank F ↥(D ⊓ R) := by
  let f := D.mkQ.comp R.subtype
  have hr : f.range = R.map D.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hk : f.ker = D.comap R.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hr, hk, finrank_comap_subtype_inf] at h
  omega

/-- The multiplicity exponent is the dimension of the image of the
relative moving subspace in the kernel quotient. -/
theorem splitCoordinateMultiplicity_eq_pow_image {G V : Type*} [Group G]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) [Fintype Y] (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (z : SplitIntervalCoordinates Y ρ L) [Fintype z.val.1]
    (hy : (Fintype.card Y : ZMod p) ≠ 0) (hj : (Fintype.card z.val.1 : ZMod p) ≠ 0) :
    let R := linear_fixed_submodule Y ρ ⊓ (subgroup_average z.val.1 ρ).ker
    splitCoordinateMultiplicity Y ρ L z = p ^ Module.finrank (ZMod p) (R.map z.val.2.mkQ) := by
  dsimp only
  rw [splitCoordinateMultiplicity_eq_pow Y ρ L z hy hj, finrank_map_mkQ_eq_sub_inf]

/-- At fixed kernel intersection, enlarging the projection increases
multiplicity. -/
theorem splitCoordinateMultiplicity_mono_projection {G V : Type*} [Group G]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) [Fintype Y] (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (z₁ z₂ : SplitIntervalCoordinates Y ρ L) [Fintype z₁.val.1] [Fintype z₂.val.1]
    (hy : (Fintype.card Y : ZMod p) ≠ 0) (h₁ : (Fintype.card z₁.val.1 : ZMod p) ≠ 0)
    (h₂ : (Fintype.card z₂.val.1 : ZMod p) ≠ 0)
    (hJ : z₁.val.1 ≤ z₂.val.1) (hD : z₁.val.2 = z₂.val.2) :
    splitCoordinateMultiplicity Y ρ L z₁ ≤ splitCoordinateMultiplicity Y ρ L z₂ := by
  let A := linear_fixed_submodule Y ρ
  let R₁ := A ⊓ (subgroup_average z₁.val.1 ρ).ker
  let R₂ := A ⊓ (subgroup_average z₂.val.1 ρ).ker
  have hr : R₁ ≤ R₂ := inf_le_inf_left A (subgroup_average_ker_mono _ _ ρ hJ h₁)
  have h := Submodule.finrank_mono (Submodule.map_mono (f := z₁.val.2.mkQ) hr)
  have h' : Module.finrank (ZMod p) (R₁.map z₁.val.2.mkQ) ≤
      Module.finrank (ZMod p) (R₂.map z₂.val.2.mkQ) :=
    h.trans_eq (congrArg (fun D : Submodule (ZMod p) V => Module.finrank (ZMod p) (R₂.map D.mkQ)) hD)
  rw [splitCoordinateMultiplicity_eq_pow_image Y ρ L z₁ hy h₁,
    splitCoordinateMultiplicity_eq_pow_image Y ρ L z₂ hy h₂]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos h'

/-- At fixed projection, enlarging the kernel intersection decreases
multiplicity. -/
theorem splitCoordinateMultiplicity_antitone_intersection {G V : Type*} [Group G]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) [Fintype Y] (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (z₁ z₂ : SplitIntervalCoordinates Y ρ L)
    (hJ : z₁.val.1 = z₂.val.1) [Fintype z₁.val.1]
    (hy : (Fintype.card Y : ZMod p) ≠ 0) (hj : (Fintype.card z₁.val.1 : ZMod p) ≠ 0)
    (hD : z₁.val.2 ≤ z₂.val.2) :
    splitCoordinateMultiplicity Y ρ L z₂ ≤ splitCoordinateMultiplicity Y ρ L z₁ := by
  obtain ⟨⟨J₁, D₁⟩, hz₁⟩ := z₁
  obtain ⟨⟨J₂, D₂⟩, hz₂⟩ := z₂
  change J₁ = J₂ at hJ
  subst J₂
  rw [splitCoordinateMultiplicity_eq_pow Y ρ L ⟨(J₁, D₁), hz₁⟩ hy hj,
    splitCoordinateMultiplicity_eq_pow Y ρ L ⟨(J₁, D₂), hz₂⟩ hy hj]
  apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
  exact Nat.sub_le_sub_left (Submodule.finrank_mono (inf_le_inf_right _ hD)) _

set_option maxHeartbeats 1200000 in
/-- If each coordinate fiber has cardinality one, its unique element
is the split subgroup on the specified coordinates. -/
theorem split_interval_sections_of_multiplicity_one {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hi : ∀ J : Subgroup G, Y ≤ J → (Y.relIndex J : ZMod p) ≠ 0)
    (hmult : ∀ z, splitCoordinateMultiplicity Y ρ L z = 1) :
    ∀ K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G),
      splitCoordinateSubgroup Y ρ L hL ≤ K →
      ∀ g ∈ K.map SemidirectProduct.rightHom, SemidirectProduct.inr g ∈ K := by
  intro K hK
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let S := {K : Subgroup E // B ≤ K}
  let x : S := ⟨K, hK⟩
  let z := splitIntervalCoordinates Y ρ L hL x
  let J := z.val.1
  let D := z.val.2
  let C := splitCoordinateSubgroup J ρ D z.property.2.2
  have hBC : B ≤ C := fun _ h => ⟨z.property.2.1 h.1, z.property.1 h.2⟩
  have hC : splitIntervalCoordinates Y ρ L hL (⟨C, hBC⟩ : S) = z := by
    apply Subtype.ext
    apply Prod.ext
    · exact splitCoordinateSubgroup_map_right J ρ D z.property.2.2
    · exact splitCoordinateSubgroup_kernelIntersection J ρ D z.property.2.2
  have hcard : Nat.card {K : S // splitIntervalCoordinates Y ρ L hL K = z} = 1 :=
    (card_splitIntervalCoordinates_fiber Y ρ L hL z (hi J z.property.1)).trans (hmult z)
  have he := (Nat.card_eq_one_iff_unique.mp hcard).1.elim
    (⟨x, rfl⟩ : {K : S // splitIntervalCoordinates Y ρ L hL K = z}) ⟨⟨C, hBC⟩, hC⟩
  have he' : K = C := congrArg (fun t : {K : S // splitIntervalCoordinates Y ρ L hL K = z} => t.val.val) he
  intro g hg
  rw [he']
  exact ⟨D.zero_mem, hg⟩

set_option maxHeartbeats 1300000 in
/-- If the entire relative moving space lies in the bottom intersection,
each overgroup contains the section on its projection. The bottom
projection need not be normal. -/
theorem split_interval_sections_of_relative_moving_le_bottom {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) [Fintype Y] [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hc : ¬ p ∣ Nat.card G)
    (hR : linear_fixed_submodule Y ρ ⊓ (subgroup_average (⊤ : Subgroup G) ρ).ker ≤ L) :
    ∀ K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G),
      splitCoordinateSubgroup Y ρ L hL ≤ K →
      ∀ g ∈ K.map SemidirectProduct.rightHom, SemidirectProduct.inr g ∈ K := by
  refine split_interval_sections_of_multiplicity_one Y ρ L hL ?_ ?_
  · intro J _ he
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp he
    exact hc (hd.trans ((Subgroup.relIndex_dvd_card (H := Y) (K := J)).trans J.card_subgroup_dvd_card))
  · intro z
    let J := z.val.1
    let D := z.val.2
    let : Fintype J := Fintype.ofFinite J
    have hn (T : Subgroup G) [Fintype T] : (Fintype.card T : ZMod p) ≠ 0 := by
      intro ht
      have hh := (ZMod.natCast_eq_zero_iff _ _).mp ht
      rw [← Nat.card_eq_fintype_card] at hh
      exact hc (hh.trans T.card_subgroup_dvd_card)
    let R := linear_fixed_submodule Y ρ ⊓ (subgroup_average J ρ).ker
    have hr : R ≤ D :=
      (inf_le_inf_left _ (subgroup_average_ker_mono J ⊤ ρ le_top (hn J))).trans
        (hR.trans z.property.2.1)
    have hm : R.map D.mkQ = ⊥ := by
      apply le_antisymm _ bot_le
      rw [Submodule.map_le_iff_le_comap]
      change R ≤ D.mkQ.ker
      rwa [Submodule.ker_mkQ]
    rw [splitCoordinateMultiplicity_eq_pow_image Y ρ L z (hn Y) (hn J)]
    change p ^ Module.finrank (ZMod p) (R.map D.mkQ) = 1
    rw [hm, finrank_bot, pow_zero]

/-- An elementary direct product compares with the original split
interval if the bottom intersection contains all relative moving directions. -/
theorem split_prime_power_projected_comparison_of_relative_moving_le_bottom {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p q a : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) [Fintype Y] [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hi : Y.index = q ^ a) (hc : ¬ p ∣ Nat.card G)
    (hR : linear_fixed_submodule Y ρ ⊓ (subgroup_average (⊤ : Subgroup G) ρ).ker ≤ L) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let Q := Multiplicative (Fin a → ZMod q)
  have hQ : Nat.card Q = Y.index := by
    change Nat.card (Fin a → ZMod q) = Y.index
    rw [hi, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card]
  obtain ⟨e, he⟩ := prime_power_interval_rank_embedding Y hi
  exact split_interval_embedding_of_sections Y ρ L hL hQ e he
    (split_interval_sections_of_relative_moving_le_bottom Y ρ L hL hc hR)

/-- The relative moving subspace condition transfers through the
canonical Sylow restriction to the original extension. -/
theorem coprime_prime_power_comparison_of_relative_moving_le_bottom {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q) (P : Sylow q G)
    [Fintype (⊤ : Subgroup (P : Subgroup G))]
    (hR :
      let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      linear_fixed_submodule Y ρ ⊓ (subgroup_average (⊤ : Subgroup (P : Subgroup G)) ρ).ker ≤ L) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  let : Fintype Y := Fintype.ofFinite Y
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  have hp : p.Prime := Fact.out
  have hcp : ¬ p ∣ Nat.card (P : Subgroup G) := by
    obtain ⟨b, hb⟩ := P.isPGroup'.exists_card_eq
    rw [hb]
    exact fun hd => (hp.coprime_iff_not_dvd.mp hc) (hp.dvd_of_dvd_pow hd)
  obtain ⟨hL, hidx, e, he⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨hcard, f, hf⟩ := split_prime_power_projected_comparison_of_relative_moving_le_bottom
    Y ρ L hL hy hcp hR
  exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance,
    hcard.trans hidx, e.trans f, fun K => (hf (e K)).trans (he K)⟩

end LeftToSolve.MO242299
