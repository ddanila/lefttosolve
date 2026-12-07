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

end LeftToSolve.MO242299
