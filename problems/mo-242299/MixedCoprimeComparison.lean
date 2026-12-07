import CoprimePrimePowerComparison

namespace LeftToSolve.MO242299


/-- A surjective map exhibits its domain as an extension by its kernel. -/
def extensionOfSurjective {E G : Type*} [Group E] [Group G]
    (f : E →* G) (hf : Function.Surjective f) : GroupExtension f.ker E G where
  inl := f.ker.subtype
  rightHom := f
  inl_injective := Subtype.coe_injective
  range_inl_eq_ker_rightHom := Subgroup.range_subtype _
  rightHom_surjective := hf

open Classical in
/-- The extension above the projected bottom has a homomorphic section
landing inside the bottom when the kernel and quotient orders are coprime. -/
theorem exists_bottom_section_of_coprime_extension {N E G : Type*}
    [Group N] [Group E] [Group G] [Finite E] [Finite G]
    (S : GroupExtension N E G) (B : Subgroup E)
    (hc : (Nat.card N).Coprime (Nat.card G)) :
    ∃ t : (B.map S.rightHom) →* B, ∀ y, S.rightHom (t y).val = y.val := by
  let f := S.rightHom.subgroupMap B
  let R := extensionOfSurjective f (S.rightHom.subgroupMap_surjective B)
  have hk : Nat.card S.rightHom.ker = Nat.card N := by
    rw [← S.range_inl_eq_ker_rightHom]
    exact (Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv).symm
  have hd : Nat.card f.ker ∣ Nat.card N := by
    have hl : f.ker.map B.subtype ≤ S.rightHom.ker := by
      rintro x ⟨y, hy, rfl⟩
      exact congrArg Subtype.val hy
    rw [← hk, ← Subgroup.card_map_of_injective (K := f.ker) (f := B.subtype) B.subtype_injective]
    exact Subgroup.card_dvd_of_le hl
  have hp : Nat.card (B.map S.rightHom) ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show B.map S.rightHom ≤ ⊤ from le_top)).trans
      (Subgroup.card_top (G := G)).dvd
  obtain ⟨t⟩ := extension_splits_of_coprime R ((hc.coprime_dvd_left hd).coprime_dvd_right hp)
  exact ⟨t.toMonoidHom, fun y => congrArg Subtype.val (t.rightHom_splitting y)⟩

open Classical in
set_option maxHeartbeats 850000 in
/-- For an elementary abelian kernel and a coprime quotient, a global
section can be conjugated to lift the projected bottom into the bottom. -/
theorem elementary_coprime_extension_splits_over_bottom {G E V : Type*}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hc : p.Coprime (Nat.card G)) :
    ∃ s : S.Splitting, ∀ b ∈ B.map S.rightHom, s b ∈ B := by
  let F := ZMod p
  let Y := B.map S.rightHom
  have hcard : Nat.card (Multiplicative V) = p ^ Module.finrank F V := by
    change Nat.card V = _
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
  have hc' : (Nat.card (Multiplicative V)).Coprime (Nat.card G) := hcard.symm ▸ hc.pow_left _
  obtain ⟨s⟩ := extension_splits_of_coprime S hc'
  obtain ⟨t, ht⟩ := exists_bottom_section_of_coprime_extension S B hc'
  let ρ := linearizePrimeModuleAction p s.conjAct
  let D := Multiplicative V ⋊[linearActionMulAut ρ] G
  let d : (Multiplicative V ⋊[s.conjAct] G) ≃* D :=
    SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) (fun g => by
      rw [show linearActionMulAut ρ = s.conjAct from linearActionMulAut_linearizePrimeModuleAction p _]
      ext x
      rfl)
  let e : E ≃* D := s.semidirectProductMulEquiv.symm.trans d
  have he (x : E) : (e x).right = S.rightHom x := by
    obtain ⟨z, rfl⟩ := s.semidirectProductMulEquiv.surjective x
    change (d (s.semidirectProductMulEquiv.symm (s.semidirectProductMulEquiv z))).right = _
    rw [MulEquiv.symm_apply_apply]
    change z.right = S.rightHom (S.inl z.left * s z.right)
    rw [map_mul, S.rightHom_inl, s.rightHom_splitting, one_mul]
  let τ := ρ.comp Y.subtype
  let c (y : Y) := Multiplicative.toAdd (e (t y).val).left
  have hcoc (x y : Y) : c (x * y) = c x + τ x (c y) := by
    have hxy : e (t (x * y)).val = e (t x).val * e (t y).val := by
      rw [map_mul]
      exact e.map_mul _ _
    have hl := congrArg (fun z : D => Multiplicative.toAdd z.left) hxy
    change c (x * y) = c x + ρ (e (t x).val).right (c y) at hl
    rwa [he, ht] at hl
  have h0 (y : Y) (hy : y ∈ (⊥ : Subgroup Y)) : c y = 0 := by
    rw [Subgroup.mem_bot] at hy
    rw [hy]
    change Multiplicative.toAdd (e (t 1).val).left = 0
    rw [map_one]
    change Multiplicative.toAdd (e 1).left = 0
    rw [map_one]
    rfl
  have hd : Nat.card Y ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show Y ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hn : (((⊥ : Subgroup Y).index : ℕ) : F) ≠ 0 := by
    rw [Subgroup.index_bot]
    intro hz
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp (hc.coprime_dvd_right hd))
      ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  obtain ⟨v, _, hv⟩ := relative_cocycle_principal (⊥ : Subgroup Y) τ hn c hcoc h0
  let n : Multiplicative V ⋊[linearActionMulAut ρ] G := SemidirectProduct.inl (Multiplicative.ofAdd v)
  let r : G →* D := (MulAut.conj n).toMonoidHom.comp SemidirectProduct.inr
  have hr (g : G) : (r g).right = g := by
    change SemidirectProduct.rightHom (n * SemidirectProduct.inr g * n⁻¹) = g
    rw [map_mul, map_mul, map_inv]
    simp [n]
  let r' := e.symm.toMonoidHom.comp r
  let s' : S.Splitting := ⟨r', fun g => by
    change S.rightHom (e.symm (r g)) = g
    rw [← he, e.apply_symm_apply, hr]⟩
  refine ⟨s', fun g hg => ?_⟩
  let y : Y := ⟨g, hg⟩
  have hact : r g = e (t y).val := by
    apply SemidirectProduct.ext
    · have hleft : Multiplicative.toAdd (r g).left = c y := by
        change Multiplicative.toAdd
          (SemidirectProduct.left (n * SemidirectProduct.inr g * n⁻¹)) = c y
        rw [hv]
        have hprod : n * (SemidirectProduct.inr g : Multiplicative V ⋊[linearActionMulAut ρ] G) =
            ⟨Multiplicative.ofAdd v, g⟩ := (SemidirectProduct.mk_eq_inl_mul_inr _ _).symm
        have hninv : n⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd (-v)) := by
          change (SemidirectProduct.inl (Multiplicative.ofAdd v))⁻¹ =
            SemidirectProduct.inl (Multiplicative.ofAdd (-v))
          rw [← map_inv]
          rfl
        rw [hprod, hninv, SemidirectProduct.mul_left]
        change v + ρ g (-v) = v - ρ g v
        rw [map_neg, sub_eq_add_neg]
      exact congrArg Multiplicative.ofAdd hleft
    · rw [hr, he, ht]
  change e.symm (r g) ∈ B
  rw [hact, e.symm_apply_apply]
  exact (t y).property


/-- When only the first projected factor acts, a split extension over a
product is the product of that factor's split extension with the second factor. -/
def splitProductProjectionEquiv {G T V : Type*} [Group G] [Group T]
    [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (ρ : G →* V ≃ₗ[ZMod p] V) :
    (Multiplicative V ⋊[linearActionMulAut (ρ.comp (MonoidHom.fst G T))] (G × T)) ≃*
      (Multiplicative V ⋊[linearActionMulAut ρ] G) × T where
  toFun x := (⟨x.left, x.right.1⟩, x.right.2)
  invFun x := ⟨x.1.left, (x.1.right, x.2)⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  map_mul' := fun _ _ => rfl

/-- A coprime mixed-prime quotient split into two prime-power factors
has the comparison if only one factor acts on the elementary layer. -/
theorem split_coprime_two_factor_projected_comparison {G T V : Type}
    [Group G] [Finite G] [Group T] [Finite T] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (Y : Subgroup G) (Z : Subgroup T) (hi : Y.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) :
    let σ := ρ.comp (MonoidHom.fst G T)
    let E := Multiplicative V ⋊[linearActionMulAut σ] (G × T)
    let B := splitCoordinateSubgroup (Y.prod Z) σ L (fun y hy => hL y.1 hy.1)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let σ := ρ.comp (MonoidHom.fst G T)
  let E := Multiplicative V ⋊[linearActionMulAut σ] (G × T)
  let G' := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup (Y.prod Z) σ L (fun y hy => hL y.1 hy.1)
  let C := splitCoordinateSubgroup Y ρ L hL
  let e := splitProductProjectionEquiv (T := T) ρ
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite G' := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have he : B.map e.toMonoidHom = C.prod Z := by
    ext x
    rw [Subgroup.map_equiv_eq_comap_symm' e B]
    change (Multiplicative.toAdd x.1.left ∈ L ∧ x.1.right ∈ Y ∧ x.2 ∈ Z) ↔
      (Multiplicative.toAdd x.1.left ∈ L ∧ x.1.right ∈ Y) ∧ x.2 ∈ Z
    exact and_assoc.symm
  have hidx : C.index = p ^ (Module.finrank F V - Module.finrank F L) * q ^ a := by
    have htop : splitKernelIntersection ρ (⊤ : Subgroup G') = ⊤ := by
      ext x
      simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
    rw [← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ C ⊤ le_top,
      splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
      Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
      Subgroup.relIndex_top_right, htop, finrank_top, hi]
  have hco : C.index.Coprime Z.index := by
    rw [hidx, hj]
    exact ((hpr.pow _ _).mul_left (hqr.pow _ _))
  let R := SemidirectProduct.toGroupExtension (linearActionMulAut ρ)
  have hcq : (C.map R.rightHom).index = q ^ a := by
    change (C.map SemidirectProduct.rightHom).index = _
    rw [splitCoordinateSubgroup_map_right, hi]
  have hC := coprime_prime_power_total_comparison R C hcq hpq
  have hZ := prime_power (Fact.out : r.Prime) Z hj
  apply lift_comparison_equiv e B
  rw [he]
  exact coprime_product_comparison C Z hco hC hZ

set_option maxHeartbeats 1400000 in
/-- A coprime transitive subgroup of the projected quotient gives a split
linear interval with the same bottom index and every relative rank preserved. -/
theorem coprime_restricted_linear_interval {G E V : Type*}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ b ∈ B.map S.rightHom, t * b = g) :
    let Y := (B.map S.rightHom).subgroupOf P
    let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
    let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
    let D := Multiplicative V ⋊[linearActionMulAut ρ] P
    ∃ (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L),
      let C := splitCoordinateSubgroup Y ρ L hL
      C.index = B.index ∧
        ∃ e : {K : Subgroup E // B ≤ K} ↪ {J : Subgroup D // C ≤ J},
          ∀ K, C.relIndex (e K).val = B.relIndex K.val := by
  let T := P.comap S.rightHom
  let B₀ := B.subgroupOf T
  let R := restrict_group_extension S P
  obtain ⟨s, hs⟩ := elementary_coprime_extension_splits_over_bottom R B₀ hc
  let f := s.semidirectProductMulEquiv.symm
  let C := B₀.map f.toMonoidHom
  have ht' := transitive_preimage_of_factorization S.rightHom B P ht
  have hindex : C.index = B.index :=
    (Subgroup.index_map_equiv B₀ f).trans (restrict_index B T ht')
  have hcoord (x : Multiplicative V ⋊[s.conjAct] P) :
      x ∈ C ↔ x.left ∈ B.comap S.inl ∧ x.right ∈ (B.map S.rightHom).subgroupOf P := by
    have hMap : B₀.map R.rightHom = (B.map S.rightHom).subgroupOf P :=
      (restricted_projection_properties S.rightHom S.rightHom_surjective B P).2.1
    rw [split_bottom_coordinate_membership R s B₀ hs, hMap]
    rfl
  let e : {K : Subgroup E // B ≤ K} ↪ {J : Subgroup (Multiplicative V ⋊[s.conjAct] P) // C ≤ J} :=
    { toFun := fun K => ⟨(K.val.subgroupOf T).map f.toMonoidHom,
        Subgroup.map_mono (Subgroup.subgroupOf_mono T K.property)⟩
      inj' := by
        intro K K' hh
        apply restrict_injective B T ht'
        exact Subtype.ext (Subgroup.map_injective f.injective (congrArg Subtype.val hh)) }
  have he (K : {K : Subgroup E // B ≤ K}) : C.relIndex (e K).val = B.relIndex K.val := by
    change (B₀.map f.toMonoidHom).relIndex ((K.val.subgroupOf T).map f.toMonoidHom) = B.relIndex K.val
    rw [Subgroup.relIndex_map_map_of_injective _ _ f.injective]
    exact restrict_relIndex K.property ht'
  let Y := (B.map S.rightHom).subgroupOf P
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let D := Multiplicative V ⋊[linearActionMulAut ρ] P
  have hact : s.conjAct = (quotientConjAction S).comp P.subtype :=
    restrictExtension_splitting_conjAct S P s
  let c : (Multiplicative V ⋊[s.conjAct] P) ≃* D :=
    SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) (fun g => by
      rw [show linearActionMulAut ρ = _ from linearActionMulAut_linearizePrimeModuleAction p _, hact]
      ext x
      rfl)
  let C' := C.map c.toMonoidHom
  have hm (x : D) : x ∈ C' ↔ Multiplicative.toAdd x.left ∈ L ∧ x.right ∈ Y := by
    change x ∈ C.map c.toMonoidHom ↔ _
    rw [Subgroup.map_equiv_eq_comap_symm' c C]
    exact hcoord (c.symm x)
  have hy : C'.map SemidirectProduct.rightHom = Y := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ((hm x).mp hx).2
    · intro hy
      exact ⟨SemidirectProduct.inr y, (hm _).mpr ⟨L.zero_mem, hy⟩, rfl⟩
  have hl : splitKernelIntersection ρ C' = L := by
    ext v
    rw [mem_splitKernelIntersection, hm]
    exact ⟨fun h => h.1, fun h => ⟨h, Y.one_mem⟩⟩
  have hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L := by
    rw [← hl]
    intro y hy'
    exact splitKernelIntersection_invariant ρ C' y (hy.symm ▸ hy')
  have hC : C' = splitCoordinateSubgroup Y ρ L hL := SetLike.ext hm
  let e' : {K : Subgroup E // B ≤ K} ↪ {K : Subgroup D // splitCoordinateSubgroup Y ρ L hL ≤ K} :=
    { toFun := fun K => ⟨(e K).val.map c.toMonoidHom, hC ▸ Subgroup.map_mono (e K).property⟩
      inj' := by
        intro K K' hh
        exact e.injective (Subtype.ext (Subgroup.map_injective c.injective (congrArg Subtype.val hh))) }
  refine ⟨hL, ?_, e', fun K => ?_⟩
  · exact (congrArg Subgroup.index hC.symm).trans ((Subgroup.index_map_equiv C c).trans hindex)
  · calc
      (splitCoordinateSubgroup Y ρ L hL).relIndex (e' K).val = C'.relIndex (e' K).val :=
        congrArg (fun J : Subgroup D => J.relIndex (e' K).val) hC.symm
      _ = C.relIndex (e K).val := Subgroup.relIndex_map_map_of_injective C (e K).val c.injective
      _ = B.relIndex K.val := he K



/-- The two-factor comparison also applies after transitive restriction
to a coprime subgroup of the projected quotient. -/
theorem coprime_two_factor_projected_comparison {G E V U T : Type}
    [Group G] [Finite G] [Group E] [Finite E] [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ x ∈ B.map S.rightHom, t * x = g)
    (hpr : p.Coprime r) (hpq : p.Coprime q) (hqr : q.Coprime r)
    (e : P ≃* U × T) (X : Subgroup U) (Z : Subgroup T)
    (hY : ((B.map S.rightHom).subgroupOf P).map e.toMonoidHom = X.prod Z)
    (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (σ : U →* V ≃ₗ[ZMod p] V)
    (hσ : ∀ g : P, linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype) g = σ (e g).1) :
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Y := (B.map S.rightHom).subgroupOf P
  let L : Submodule F V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let D := Multiplicative V ⋊[linearActionMulAut ρ] P
  let τ := σ.comp (MonoidHom.fst U T)
  let D' := Multiplicative V ⋊[linearActionMulAut τ] (U × T)
  let : Finite D := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite D' := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, j, _⟩ := coprime_restricted_linear_interval S B P hc ht
  let C := splitCoordinateSubgroup Y ρ L hL
  let c : D ≃* D' :=
    SemidirectProduct.congr (MulEquiv.refl _) e (fun g => by
      have hh := hσ g
      change ρ g = τ (e g) at hh
      ext v
      change Multiplicative.ofAdd (ρ g (Multiplicative.toAdd v)) =
        Multiplicative.ofAdd (τ (e g) (Multiplicative.toAdd v))
      rw [hh])
  have hL' (x : U) (hx : x ∈ X) (v : V) (hv : v ∈ L) : σ x v ∈ L := by
    let y := e.symm (x, 1)
    have hy : y ∈ Y := by
      have hh : (x, (1 : T)) ∈ Y.map e.toMonoidHom := hY.symm ▸ ⟨hx, Z.one_mem⟩
      rw [Subgroup.map_equiv_eq_comap_symm' e Y] at hh
      exact hh
    have hh := hL y hy v hv
    have hy' : (e y).1 = x := congrArg Prod.fst (e.apply_symm_apply (x, 1))
    rwa [show ρ y = σ (e y).1 from hσ y, hy'] at hh
  have hC : C.map c.toMonoidHom = splitCoordinateSubgroup (X.prod Z) τ L
      (fun x hx => hL' x.1 hx.1) := by
    ext x
    rw [Subgroup.map_equiv_eq_comap_symm' c C]
    change (Multiplicative.toAdd x.left ∈ L ∧ e.symm x.right ∈ Y) ↔
      (Multiplicative.toAdd x.left ∈ L ∧ x.right ∈ X.prod Z)
    rw [← hY, Subgroup.map_equiv_eq_comap_symm' e Y]
    rfl
  have hmodel := split_coprime_two_factor_projected_comparison hpq hpr hqr X Z hi hj σ L hL'
  have hD : ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = C.index ∧
      Nat.card {K : Subgroup D // C ≤ K} ≤ Nat.card (Subgroup Γ) := by
    apply lift_comparison_equiv c C
    rw [hC]
    exact hmodel
  obtain ⟨Γ, _, hcard, hcount⟩ := hD
  exact ⟨Γ, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding j).trans hcount⟩


/-- Quotienting an ambient-invariant bottom intersection preserves
the index and injects its interval into the quotient split interval. -/
theorem split_module_quotient_interval_embedding {G V : Type*}
    [Group G] [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let τ := quotientModuleAction ρ L hL
    let E' := Multiplicative (V ⧸ L) ⋊[linearActionMulAut τ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let B' := Y.map (SemidirectProduct.inr : G →* E')
    B'.index = B.index ∧ Nonempty ({K : Subgroup E // B ≤ K} ↪ {K : Subgroup E' // B' ≤ K}) := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let τ := quotientModuleAction ρ L hL
  let E' := Multiplicative (V ⧸ L) ⋊[linearActionMulAut τ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let B' := Y.map (SemidirectProduct.inr : G →* E')
  let f := splitModuleQuotientHom ρ L hL
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨v, hv⟩ := L.mkQ_surjective (Multiplicative.toAdd x.left)
    exact ⟨⟨Multiplicative.ofAdd v, x.right⟩, SemidirectProduct.ext (congrArg Multiplicative.ofAdd hv) rfl⟩
  have hker : f.ker ≤ B := by
    intro x hx
    have hl := congrArg (fun z : E' => Multiplicative.toAdd z.left) hx
    change L.mkQ (Multiplicative.toAdd x.left) = 0 at hl
    have hr : x.right = 1 := congrArg (fun z : E' => z.right) hx
    have hl' : Multiplicative.toAdd x.left ∈ L.mkQ.ker := LinearMap.mem_ker.mpr hl
    exact ⟨Submodule.ker_mkQ L ▸ hl', hr.symm ▸ Y.one_mem⟩
  have hB : B.map f = B' := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hh : L.mkQ (Multiplicative.toAdd z.left) = 0 :=
        LinearMap.mem_ker.mp (show Multiplicative.toAdd z.left ∈ L.mkQ.ker from
          (Submodule.ker_mkQ L).symm ▸ hz.1)
      exact ⟨z.right, hz.2, SemidirectProduct.ext (congrArg Multiplicative.ofAdd hh.symm) rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨SemidirectProduct.inr y, ⟨L.zero_mem, hy⟩, by
        apply SemidirectProduct.ext
        · change Multiplicative.ofAdd (L.mkQ 0) = 1
          rw [map_zero]
          rfl
        · rfl⟩
  refine ⟨(congrArg Subgroup.index hB.symm).trans (B.index_map_eq hf hker),
    ⟨⟨fun K => ⟨K.val.map f, hB.ge.trans (Subgroup.map_mono K.property)⟩, ?_⟩⟩⟩
  intro K J he
  have hh := congrArg (Subgroup.comap f) (congrArg Subtype.val he)
  rw [Subgroup.comap_map_eq_self (hker.trans K.property), Subgroup.comap_map_eq_self (hker.trans J.property)] at hh
  exact Subtype.ext hh

/-- It suffices that the second quotient factor acts trivially after
factoring the globally invariant bottom intersection. -/
theorem coprime_two_factor_projected_comparison_of_quotient_action {G E V U T : Type}
    [Group G] [Finite G] [Group E] [Finite E] [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ x ∈ B.map S.rightHom, t * x = g)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (e : P ≃* U × T) (X : Subgroup U) (Z : Subgroup T)
    (hY : ((B.map S.rightHom).subgroupOf P).map e.toMonoidHom = X.prod Z)
    (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (hL :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
      ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hσ :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
      ∃ σ : U →* (V ⧸ L) ≃ₗ[ZMod p] (V ⧸ L),
        ∀ g : P, quotientModuleAction ρ L hL g = σ (e g).1) :
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Y := (B.map S.rightHom).subgroupOf P
  let L : Submodule F V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let Q := V ⧸ L
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let β := quotientModuleAction ρ L hL
  let E' := Multiplicative Q ⋊[linearActionMulAut β] P
  let B' := Y.map (SemidirectProduct.inr : P →* E')
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Finite E' := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL₀, hi₀, j₀, _⟩ := coprime_restricted_linear_interval S B P hc ht
  obtain ⟨hi₁, ⟨j₁⟩⟩ := split_module_quotient_interval_embedding Y ρ L hL
  obtain ⟨σ, hs⟩ := hσ
  let τ := σ.comp (MonoidHom.fst U T)
  let E'' := Multiplicative Q ⋊[linearActionMulAut τ] (U × T)
  let : Finite E'' := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let c : E' ≃* E'' :=
    SemidirectProduct.congr (MulEquiv.refl _) e (fun g => by
      have hh := hs g
      change β g = τ (e g) at hh
      ext v
      change Multiplicative.ofAdd (β g (Multiplicative.toAdd v)) =
        Multiplicative.ofAdd (τ (e g) (Multiplicative.toAdd v))
      rw [hh])
  have h0 (g : U) (_ : g ∈ X) (v : Q) (hv : v ∈ (⊥ : Submodule F Q)) :
      σ g v ∈ (⊥ : Submodule F Q) := by
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  let B'' := splitCoordinateSubgroup (X.prod Z) τ (⊥ : Submodule F Q) (fun x hx => h0 x.1 hx.1)
  have he : B'.map c.toMonoidHom = B'' := by
    have hc' : c.toMonoidHom.comp (SemidirectProduct.inr : P →* E') =
        (SemidirectProduct.inr : U × T →* E'').comp e.toMonoidHom := by
      apply MonoidHom.ext
      intro x
      apply SemidirectProduct.ext
      · change Multiplicative.ofAdd (0 : Q) = 1
        rfl
      · rfl
    change (Y.map (SemidirectProduct.inr : P →* E')).map c.toMonoidHom = _
    rw [Subgroup.map_map, hc', ← Subgroup.map_map, show Y.map e.toMonoidHom = X.prod Z from hY]
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨Submodule.zero_mem _, hg⟩
    · intro hx
      refine ⟨x.right, hx.2, SemidirectProduct.ext ?_ rfl⟩
      have h := hx.1
      change Multiplicative.toAdd x.left ∈ (⊥ : Submodule F Q) at h
      rw [Submodule.mem_bot] at h
      exact (congrArg Multiplicative.ofAdd h).symm
  have hm := split_coprime_two_factor_projected_comparison hpq hpr hqr X Z hi hj σ
    (⊥ : Submodule F Q) h0
  have hmodel : ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = B'.index ∧
      Nat.card {K : Subgroup E' // B' ≤ K} ≤ Nat.card (Subgroup Γ) := by
    apply lift_comparison_equiv c B'
    rw [he]
    exact hm
  obtain ⟨Γ, _, hcard, hcount⟩ := hmodel
  exact ⟨Γ, inferInstance, hcard.trans (hi₁.trans hi₀),
    (Finite.card_le_of_embedding (j₀.trans j₁)).trans hcount⟩

end LeftToSolve.MO242299
