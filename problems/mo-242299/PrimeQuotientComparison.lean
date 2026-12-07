import AbelianLayerComparison
import Mathlib.GroupTheory.IndexNormal

namespace LeftToSolve.MO242299

/-- Transitivity of a subgroup on the quotient lifts to its preimage
without any assumption on its intersection with the bottom. -/
theorem transitive_preimage_of_factorization {E G : Type*} [Group E] [Group G]
    (f : E →* G) (B : Subgroup E) (P : Subgroup G)
    (h : ∀ g : G, ∃ x ∈ P, ∃ b ∈ B.map f, x * b = g) :
    ∀ x : E, ∃ t ∈ P.comap f, ∃ b ∈ B, t * b = x := by
  intro x
  obtain ⟨y, hy, z, ⟨b, hb, rfl⟩, he⟩ := h (f x)
  refine ⟨x * b⁻¹, ?_, b, hb, inv_mul_cancel_right x b⟩
  change f (x * b⁻¹) ∈ P
  rw [map_mul, map_inv, ← he, mul_inv_cancel_right]
  exact hy

/-- Above a prime-power quotient index, the preimage of a Sylow subgroup
is transitive and still has the same normal layer. -/
theorem sylow_preimage_transitive {E G : Type*} [Group E] [Group G] [Finite G]
    {q a : ℕ} [Fact q.Prime] (f : E →* G) (B : Subgroup E)
    (hi : (B.map f).index = q ^ a) (P : Sylow q G) :
    ∀ x : E, ∃ t ∈ (P : Subgroup G).comap f, ∃ b ∈ B, t * b = x :=
  transitive_preimage_of_factorization f B P (sylow_transitive (B.map f) hi P)

/-- Restricting a surjection to the preimage of a subgroup pulls back
its fibres and sends the restricted bottom to the intersected bottom. -/
theorem restricted_projection_properties {E G : Type*} [Group E] [Group G]
    (f : E →* G) (hf : Function.Surjective f) (B : Subgroup E) (P : Subgroup G) :
    let T := P.comap f
    let π : T →* P := (f.comp T.subtype).codRestrict P fun x => x.property
    Function.Surjective π ∧ (B.subgroupOf T).map π = (B.map f).subgroupOf P ∧
      π.ker = f.ker.subgroupOf T := by
  dsimp only
  constructor
  · intro y
    obtain ⟨x, hx⟩ := hf y.val
    have hp : f x ∈ P := hx.symm ▸ y.property
    exact ⟨⟨x, hp⟩, Subtype.ext hx⟩
  · constructor
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, hx, rfl⟩
      · rintro ⟨x, hx, he⟩
        have hp : f x ∈ P := he.symm ▸ y.property
        exact ⟨⟨x, hp⟩, hx, Subtype.ext he⟩
    · ext x
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- A coprime extension over a prime-power group splits by a section that
takes the projected bottom into the bottom. -/
theorem prime_power_extension_splits_over_bottom {N E G : Type*}
    [Group N] [Group E] [Group G] [Finite E] [Finite G]
    {q : ℕ} [Fact q.Prime] (S : GroupExtension N E G) (B : Subgroup E)
    (hG : IsPGroup q G) (hc : q.Coprime (Nat.card N)) :
    ∃ s : S.Splitting, ∀ b ∈ B.map S.rightHom, s b ∈ B := by
  classical
  let f := S.rightHom
  let U : Sylow q B := default
  obtain ⟨P, hP⟩ := U.exists_comap_subtype_eq
  have hk : Nat.card f.ker = Nat.card N := by
    change Nat.card S.rightHom.ker = _
    rw [← S.range_inl_eq_ker_rightHom]
    exact (Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv).symm
  have hd : Disjoint (P : Subgroup E) f.ker := by
    obtain ⟨k, hkP⟩ := P.isPGroup'.exists_card_eq
    have h₁ := Subgroup.card_dvd_of_le (show (P : Subgroup E) ⊓ f.ker ≤ (P : Subgroup E) from inf_le_left)
    have h₂ := Subgroup.card_dvd_of_le (show (P : Subgroup E) ⊓ f.ker ≤ f.ker from inf_le_right)
    rw [hkP] at h₁
    rw [hk] at h₂
    exact disjoint_iff.mpr (Subgroup.card_eq_one.mp (Nat.eq_one_of_dvd_coprimes (hc.pow_left k) h₁ h₂))
  let t := f.comp (P : Subgroup E).subtype
  have ht : Function.Injective t := by
    apply t.ker_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro x hx
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.disjoint_def.mp hd x.property hx))
  have hPt : (P : Subgroup E).map f = ⊤ :=
    ((P.mapSurjective S.rightHom_surjective).is_maximal' (hG.to_subgroup ⊤) le_top).symm
  have ht' : Function.Surjective t := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact hPt
  let e := MulEquiv.ofBijective t ⟨ht, ht'⟩
  let s : S.Splitting := ⟨(P : Subgroup E).subtype.comp e.symm.toMonoidHom, e.apply_symm_apply⟩
  let fB := f.subgroupMap B
  have hBt : (U : Subgroup B).map fB = ⊤ :=
    ((U.mapSurjective (f.subgroupMap_surjective B)).is_maximal'
      ((hG.to_subgroup (B.map f)).to_subgroup ⊤) le_top).symm
  refine ⟨s, ?_⟩
  intro b hb
  have hh : (⟨b, hb⟩ : B.map f) ∈ (U : Subgroup B).map fB :=
    hBt.symm ▸ Subgroup.mem_top _
  obtain ⟨x, hx, he⟩ := Subgroup.mem_map.mp hh
  have hxP : x ∈ (P : Subgroup E).subgroupOf B := by
    change x ∈ (P : Subgroup E).comap B.subtype
    rw [hP]
    exact hx
  let y : (P : Subgroup E) := ⟨x.val, hxP⟩
  have hty : e y = b := congrArg Subtype.val he
  change (e.symm b).val ∈ B
  rw [← hty, e.symm_apply_apply]
  exact x.property

/-- If a section lifts the projected bottom into the bottom, the bottom
has independent kernel and quotient coordinates in the split model. -/
theorem split_bottom_coordinate_membership {N E G : Type*}
    [Group N] [Group E] [Group G] (S : GroupExtension N E G)
    (s : S.Splitting) (B : Subgroup E) (hb : ∀ b ∈ B.map S.rightHom, s b ∈ B)
    (x : N ⋊[s.conjAct] G) :
    x ∈ B.map s.semidirectProductMulEquiv.symm.toMonoidHom ↔
      x.left ∈ B.comap S.inl ∧ x.right ∈ B.map S.rightHom := by
  let e := s.semidirectProductMulEquiv
  have he : x ∈ B.map e.symm.toMonoidHom ↔ e x ∈ B := by
    constructor
    · rintro ⟨b, hb, rfl⟩
      change e (e.symm b) ∈ B
      rwa [e.apply_symm_apply]
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
  rw [he]
  have hx : e x = S.inl x.left * s x.right := rfl
  constructor
  · intro hm
    have hr : x.right ∈ B.map S.rightHom := by
      refine ⟨e x, hm, ?_⟩
      rw [hx, map_mul, S.rightHom_inl, s.rightHom_splitting, one_mul]
    refine ⟨?_, hr⟩
    change S.inl x.left ∈ B
    have hl := B.mul_mem hm (B.inv_mem (hb _ hr))
    rwa [hx, mul_inv_cancel_right] at hl
  · rintro ⟨hl, hr⟩
    rw [hx]
    exact B.mul_mem hl (hb _ hr)

open Classical in
/-- The averaging projector for a subgroup whose order is invertible
in the coefficient field. -/
noncomputable def subgroup_average {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) : V →ₗ[F] V :=
  (Fintype.card Y : F)⁻¹ • ∑ y : Y, (ρ y.val).toLinearMap

theorem subgroup_average_apply {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (v : V) :
    subgroup_average Y ρ v = (Fintype.card Y : F)⁻¹ • ∑ y : Y, ρ y.val v := by
  simp only [subgroup_average, LinearMap.smul_apply, LinearMap.sum_apply, LinearEquiv.coe_coe]

/-- Every subgroup-invariant subspace is preserved by averaging. -/
theorem subgroup_average_mem {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (L : Submodule F V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) {v : V} (hv : v ∈ L) :
    subgroup_average Y ρ v ∈ L := by
  rw [subgroup_average_apply]
  exact L.smul_mem _ (L.sum_mem fun y _ => hL y.val y.property v hv)

/-- A subgroup average always lands in the fixed subspace. -/
theorem subgroup_average_fixed {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (v : V) (y : Y) :
    ρ y.val (subgroup_average Y ρ v) = subgroup_average Y ρ v := by
  classical
  rw [subgroup_average_apply, map_smul, map_sum]
  apply congrArg ((Fintype.card Y : F)⁻¹ • ·)
  simp_rw [← LinearEquiv.mul_apply, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft y) (fun z : Y => ρ z.val v)

/-- Averaging fixes the subgroup-invariant vectors when the subgroup
order is invertible. -/
theorem subgroup_average_eq_self_of_fixed {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hi : (Fintype.card Y : F) ≠ 0)
    (v : V) (hv : ∀ y : Y, ρ y.val v = v) :
    subgroup_average Y ρ v = v := by
  rw [subgroup_average_apply]
  simp only [hv, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hi, one_smul]

/-- Averaging over a normal subgroup commutes with the ambient action. -/
theorem subgroup_average_commutes {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Y.Normal] [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (g : G) (v : V) :
    ρ g (subgroup_average Y ρ v) = subgroup_average Y ρ (ρ g v) := by
  classical
  rw [subgroup_average_apply, subgroup_average_apply, map_smul, map_sum]
  apply congrArg ((Fintype.card Y : F)⁻¹ • ·)
  calc
    _ = ∑ y : Y, ρ ((MulAut.conjNormal g y : Y) : G) (ρ g v) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← map_mul, ← map_mul,
        MulAut.conjNormal_apply, inv_mul_cancel_right]
    _ = _ := Equiv.sum_comp (MulAut.conjNormal g).toEquiv (fun y : Y => ρ y.val (ρ g v))

/-- The extension above a quotient subgroup retains the full kernel. -/
def restrict_group_extension {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (P : Subgroup G) :
    GroupExtension N (P.comap S.rightHom) P := by
  let T := P.comap S.rightHom
  let π : T →* P := (S.rightHom.comp T.subtype).codRestrict P fun x => x.property
  let i := S.inl.codRestrict T (fun x => by
    change S.rightHom (S.inl x) ∈ P
    rw [S.rightHom_inl]
    exact P.one_mem)
  refine
    { inl := i
      rightHom := π
      inl_injective := fun _ _ h => S.inl_injective (congrArg Subtype.val h)
      range_inl_eq_ker_rightHom := ?_
      rightHom_surjective := (restricted_projection_properties S.rightHom S.rightHom_surjective ⊥ P).1 }
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact Subtype.ext (S.rightHom_inl n)
  · intro hx
    have hh : x.val ∈ S.rightHom.ker := congrArg Subtype.val hx
    obtain ⟨n, h⟩ := S.range_inl_eq_ker_rightHom.symm ▸ hh
    exact ⟨n, Subtype.ext h⟩

open Classical in
/-- For a prime-power projected index and a coprime kernel, restriction to
the preimage of a Sylow subgroup gives a split model with the same bottom
and an injection preserving every relative rank. -/
theorem sylow_restricted_split_interval {N E G : Type*}
    [Group N] [Group E] [Group G] [Finite E] [Finite G]
    {q a : ℕ} [Fact q.Prime] (S : GroupExtension N E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : q.Coprime (Nat.card N))
    (P : Sylow q G) :
    let T := (P : Subgroup G).comap S.rightHom
    let B₀ := B.subgroupOf T
    let R := restrict_group_extension S P
    ∃ (s : R.Splitting),
      let D := N ⋊[s.conjAct] (P : Subgroup G)
      let C := B₀.map s.semidirectProductMulEquiv.symm.toMonoidHom
      C.index = B.index ∧
        (∀ x : D, x ∈ C ↔ x.left ∈ B.comap S.inl ∧ x.right ∈ (B.map S.rightHom).subgroupOf P) ∧
        ∃ e : {K : Subgroup E // B ≤ K} ↪ {J : Subgroup D // C ≤ J},
          ∀ K, C.relIndex (e K).val = B.relIndex K.val := by
  classical
  let T := (P : Subgroup G).comap S.rightHom
  let B₀ := B.subgroupOf T
  let R := restrict_group_extension S P
  have ht := sylow_preimage_transitive S.rightHom B hi P
  obtain ⟨s, hs⟩ := prime_power_extension_splits_over_bottom R B₀ P.isPGroup' hc
  let D := N ⋊[s.conjAct] (P : Subgroup G)
  let f := s.semidirectProductMulEquiv.symm
  let C := B₀.map f.toMonoidHom
  have hidx : C.index = B.index :=
    (Subgroup.index_map_equiv B₀ f).trans (restrict_index B T ht)
  let mapB (K : {K : Subgroup E // B ≤ K}) : {J : Subgroup T // B₀ ≤ J} :=
    ⟨K.val.subgroupOf T, Subgroup.subgroupOf_mono T K.property⟩
  let mapD (K : {J : Subgroup T // B₀ ≤ J}) : {J : Subgroup D // C ≤ J} :=
    ⟨K.val.map f.toMonoidHom, Subgroup.map_mono K.property⟩
  have hB : Function.Injective mapB := restrict_injective B T ht
  have hD : Function.Injective mapD := by
    intro K L h
    exact Subtype.ext (Subgroup.map_injective f.injective (congrArg Subtype.val h))
  refine ⟨s, hidx, ?_, ⟨mapD ∘ mapB, hD.comp hB⟩, ?_⟩
  · intro x
    have hMap : B₀.map R.rightHom = (B.map S.rightHom).subgroupOf P :=
      (restricted_projection_properties S.rightHom S.rightHom_surjective B P).2.1
    rw [split_bottom_coordinate_membership R s B₀ hs, hMap]
    rfl
  · intro K
    change (B₀.map f.toMonoidHom).relIndex ((K.val.subgroupOf T).map f.toMonoidHom) = B.relIndex K.val
    rw [Subgroup.relIndex_map_map_of_injective _ _ f.injective]
    exact restrict_relIndex K.property ht

/-- If the subgroup order is invertible, each invariant subspace splits
into its fixed part and the kernel of the averaging projection. -/
theorem invariant_submodule_eq_fixed_sup_moving {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hi : (Fintype.card Y : F) ≠ 0)
    (L : Submodule F V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) :
    let A := subgroup_average Y ρ
    L = (L ⊓ A.range) ⊔ (L ⊓ A.ker) ∧ Disjoint A.range A.ker := by
  let A := subgroup_average Y ρ
  have hav (v : V) : A (A v) = A v :=
    subgroup_average_eq_self_of_fixed Y ρ hi (A v) (subgroup_average_fixed Y ρ v)
  constructor
  · apply le_antisymm _ (sup_le inf_le_left inf_le_left)
    intro v hv
    have hl : A v ∈ L := subgroup_average_mem Y ρ L hL hv
    have hx : A v ∈ L ⊓ A.range := ⟨hl, ⟨v, rfl⟩⟩
    have hy : v - A v ∈ L ⊓ A.ker := by
      refine ⟨L.sub_mem hv hl, ?_⟩
      change A (v - A v) = 0
      rw [map_sub, hav, sub_self]
    have h := ((L ⊓ A.range) ⊔ (L ⊓ A.ker)).add_mem
      ((show L ⊓ A.range ≤ _ from le_sup_left) hx) ((show L ⊓ A.ker ≤ _ from le_sup_right) hy)
    simpa [add_sub_cancel] using h
  · rw [disjoint_iff_inf_le]
    rintro v ⟨⟨x, rfl⟩, hx⟩
    exact (Submodule.mem_bot F).mpr ((hav x).symm.trans hx)

/-- A fixed quotient vector has a fixed representative, obtained by
averaging any lift. -/
theorem exists_fixed_representative_of_fixed_quotient {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hi : (Fintype.card Y : F) ≠ 0)
    (L : Submodule F V) (v : V) (hv : ∀ y : Y, ρ y.val v - v ∈ L) :
    ∃ x : V, (∀ y : Y, ρ y.val x = x) ∧ x - v ∈ L := by
  refine ⟨subgroup_average Y ρ v, subgroup_average_fixed Y ρ v, ?_⟩
  have he (y : Y) : L.mkQ (ρ y.val v) = L.mkQ v := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hv y
  rw [← Submodule.ker_mkQ L, LinearMap.mem_ker, map_sub, sub_eq_zero,
    subgroup_average_apply, map_smul, map_sum]
  simp only [he, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hi, one_smul]

open Classical in
/-- Over a normal bottom of prime index, a relative cocycle is determined
by its value at a lift of a quotient generator. -/
theorem prime_index_relative_cocycle_card_le_coefficients {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V] [Finite V]
    (Y : Subgroup G) [Y.Normal] (hi : Y.index.Prime) (ρ : G →* V ≃ₗ[F] V) :
    Nat.card {c : G → V // (∀ x y, c (x * y) = c x + ρ x (c y)) ∧ ∀ y ∈ Y, c y = 0} ≤
      Nat.card V := by
  classical
  let f := QuotientGroup.mk' Y
  let : Finite (G ⧸ Y) := Nat.finite_of_card_ne_zero hi.ne_zero
  let : Fact Y.index.Prime := ⟨hi⟩
  have hC : IsCyclic (G ⧸ Y) := isCyclic_of_prime_card (p := Y.index) rfl
  obtain ⟨t, ht⟩ := hC.exists_generator
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective Y t
  let C := {c : G → V // (∀ x y, c (x * y) = c x + ρ x (c y)) ∧ ∀ y ∈ Y, c y = 0}
  let eval (c : C) := c.val x
  apply Nat.card_le_card_of_injective eval
  intro c d h
  have hpow (k : ℕ) : c.val (x ^ k) = d.val (x ^ k) := by
    induction k with
    | zero => rw [pow_zero, c.property.2 1 Y.one_mem, d.property.2 1 Y.one_mem]
    | succ k ih => rw [pow_succ, c.property.1, d.property.1, ih, show c.val x = d.val x from h]
  apply Subtype.ext
  funext z
  obtain ⟨k, hk⟩ : f z ∈ Submonoid.powers t := mem_powers_iff_mem_zpowers.mpr (ht (f z))
  change t ^ k = f z at hk
  have hz : (x ^ k)⁻¹ * z ∈ Y := by
    have hf : (x ^ k)⁻¹ * z ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hx, hk, inv_mul_cancel]
    rwa [QuotientGroup.ker_mk' Y] at hf
  have hc := c.property.1 (x ^ k) ((x ^ k)⁻¹ * z)
  have hd := d.property.1 (x ^ k) ((x ^ k)⁻¹ * z)
  rw [mul_inv_cancel_left, c.property.2 _ hz, map_zero, add_zero] at hc
  rw [mul_inv_cancel_left, d.property.2 _ hz, map_zero, add_zero] at hd
  exact hc.trans ((hpow k).trans hd.symm)

/-- The submodule fixed by a specified subgroup under a linear action. -/
def linear_fixed_submodule {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) (ρ : G →* V ≃ₗ[F] V) :
    Submodule F V where
  carrier := {v | ∀ y ∈ Y, ρ y v = v}
  zero_mem' := fun y _ => map_zero (ρ y)
  add_mem' := by
    intro x y hx hy g hg
    rw [map_add, hx g hg, hy g hg]
  smul_mem' := by
    intro a v hv g hg
    rw [map_smul, hv g hg]

/-- At invertible bottom index, relative cocycles are parametrized by the
bottom-fixed module modulo the ambient-fixed module. -/
theorem relative_cocycle_card_eq_fixed_quotient {G F V : Type*} [Group G] [Finite G]
    [Field F] [AddCommGroup V] [Module F V] (Y : Subgroup G) (ρ : G →* V ≃ₗ[F] V)
    (hi : (Y.index : F) ≠ 0) :
    let A := linear_fixed_submodule Y ρ
    let U := (linear_fixed_submodule ⊤ ρ).comap A.subtype
    Nat.card {c : G → V // (∀ x y, c (x * y) = c x + ρ x (c y)) ∧ ∀ y ∈ Y, c y = 0} =
      Nat.card (A ⧸ U) := by
  let A := linear_fixed_submodule Y ρ
  let U := (linear_fixed_submodule ⊤ ρ).comap A.subtype
  let δ : A →ₗ[F] (G → V) :=
    { toFun := fun v g => v.val - ρ g v.val
      map_add' := by
        intro x y
        funext g
        change x.val + y.val - ρ g (x.val + y.val) =
          (x.val - ρ g x.val) + (y.val - ρ g y.val)
        rw [map_add]
        abel
      map_smul' := by
        intro a v
        funext g
        change a • v.val - ρ g (a • v.val) = a • (v.val - ρ g v.val)
        rw [map_smul, smul_sub] }
  have hk : δ.ker = U := by
    ext x
    constructor
    · intro h g _
      have hh : δ x g = 0 := congrFun (LinearMap.mem_ker.mp h) g
      exact (sub_eq_zero.mp hh).symm
    · intro h
      apply LinearMap.mem_ker.mpr
      funext g
      change x.val - ρ g x.val = 0
      have hx : ρ g x.val = x.val := h g (Subgroup.mem_top _)
      rw [hx, sub_self]
  have hr (c : G → V) : c ∈ δ.range ↔
      (∀ x y, c (x * y) = c x + ρ x (c y)) ∧ ∀ y ∈ Y, c y = 0 := by
    constructor
    · rintro ⟨v, rfl⟩
      constructor
      · intro x y
        change v.val - ρ (x * y) v.val = v.val - ρ x v.val + ρ x (v.val - ρ y v.val)
        rw [map_mul, LinearEquiv.mul_apply, map_sub]
        abel
      · intro y hy
        change v.val - ρ y v.val = 0
        rw [v.property y hy, sub_self]
    · rintro ⟨hc, hY⟩
      obtain ⟨v, hv, he⟩ := relative_cocycle_principal Y ρ hi c hc hY
      exact ⟨⟨v, hv⟩, funext fun g => (he g).symm⟩
  let e := Equiv.subtypeEquivRight hr
  dsimp only
  change _ = Nat.card (A ⧸ U)
  rw [← Nat.card_congr e, ← hk]
  exact (Nat.card_congr δ.quotKerEquivRange.toEquiv).symm

/-- Automorphisms of an elementary abelian group are linear over its
prime field. -/
def linearizePrimeModuleAutomorphism {V : Type*} [AddCommGroup V] (p : ℕ)
    [Module (ZMod p) V] (e : MulAut (Multiplicative V)) : V ≃ₗ[ZMod p] V := by
  let a : V ≃+ V :=
    { toEquiv := e.toEquiv
      map_add' := fun x y => e.map_mul x y }
  exact { a with map_smul' := ZMod.map_smul a.toAddMonoidHom }

/-- Linearization of a group action on an elementary abelian group. -/
def linearizePrimeModuleAction {G V : Type*} [Group G] [AddCommGroup V] (p : ℕ)
    [Module (ZMod p) V] (φ : G →* MulAut (Multiplicative V)) :
    G →* V ≃ₗ[ZMod p] V where
  toFun g := linearizePrimeModuleAutomorphism p (φ g)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change (φ 1) (Multiplicative.ofAdd x) = Multiplicative.ofAdd x
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    change (φ (g * h)) (Multiplicative.ofAdd x) = (φ g) ((φ h) (Multiplicative.ofAdd x))
    rw [map_mul, MulAut.mul_apply]

/-- Linearization recovers the original action on the multiplicative
carrier of the prime module. -/
theorem linearActionMulAut_linearizePrimeModuleAction {G V : Type*} [Group G]
    [AddCommGroup V] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    (φ : G →* MulAut (Multiplicative V)) :
    linearActionMulAut (linearizePrimeModuleAction p φ) = φ := by
  ext g v
  rfl

/-- A stable coefficient submodule can be factored out of a linear action. -/
def quotientModuleAction {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) (L : Submodule F V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) :
    G →* (V ⧸ L) ≃ₗ[F] (V ⧸ L) := by
  let f (g : G) := L.mapQ L (ρ g).toLinearMap (hL g)
  have h₁ : f 1 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := L.mkQ_surjective x
    change L.mkQ (ρ 1 v) = L.mkQ v
    rw [map_one]
    rfl
  have hm (g h : G) : (f g).comp (f h) = f (g * h) := by
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := L.mkQ_surjective x
    change L.mkQ (ρ g (ρ h v)) = L.mkQ (ρ (g * h) v)
    rw [map_mul, LinearEquiv.mul_apply]
  let e (g : G) : (V ⧸ L) ≃ₗ[F] (V ⧸ L) :=
    LinearEquiv.ofLinearMap (f := f g) (g := f g⁻¹)
      (by rw [hm, mul_inv_cancel, h₁]) (by rw [hm, inv_mul_cancel, h₁])
  exact
    { toFun := e
      map_one' := LinearEquiv.ext fun x => DFunLike.congr_fun h₁ x
      map_mul' := fun g h => LinearEquiv.ext fun x => (DFunLike.congr_fun (hm g h) x).symm }

theorem quotientModuleAction_mkQ {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (ρ : G →* V ≃ₗ[F] V) (L : Submodule F V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (g : G) (v : V) :
    quotientModuleAction ρ L hL g (L.mkQ v) = L.mkQ (ρ g v) := rfl

/-- Fixed vectors commute with taking an invariant quotient when the
subgroup order is invertible. -/
noncomputable def fixedQuotientEquiv {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hi : (Fintype.card Y : F) ≠ 0)
    (L : Submodule F V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) :
    let A := linear_fixed_submodule Y ρ
    (A ⧸ L.comap A.subtype) ≃ₗ[F] linear_fixed_submodule Y (quotientModuleAction ρ L hL) := by
  let A := linear_fixed_submodule Y ρ
  let Z := linear_fixed_submodule Y (quotientModuleAction ρ L hL)
  let f : A →ₗ[F] Z := (L.mkQ.comp A.subtype).codRestrict Z (fun v => by
    intro y hy
    change quotientModuleAction ρ L hL y (L.mkQ v.val) = L.mkQ v.val
    rw [quotientModuleAction_mkQ, v.property y hy])
  have hk : f.ker = L.comap A.subtype := by
    ext x
    rw [LinearMap.mem_ker, ← Subtype.val_inj]
    change L.mkQ x.val = 0 ↔ x.val ∈ L
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨v, hv⟩ := L.mkQ_surjective z.val
    have hmod (y : Y) : ρ y.val v - v ∈ L := by
      have h := z.property y.val y.property
      rw [← hv, quotientModuleAction_mkQ] at h
      rw [← Submodule.ker_mkQ L, LinearMap.mem_ker, map_sub, h, sub_self]
    obtain ⟨x, hx, hxL⟩ := exists_fixed_representative_of_fixed_quotient Y ρ hi L v hmod
    refine ⟨⟨x, fun y hy => hx ⟨y, hy⟩⟩, Subtype.ext ?_⟩
    change L.mkQ x = z.val
    have h := LinearMap.mem_ker.mp (show x - v ∈ L.mkQ.ker from (Submodule.ker_mkQ L).symm ▸ hxL)
    rw [map_sub, sub_eq_zero] at h
    exact h.trans hv
  change (A ⧸ L.comap A.subtype) ≃ₗ[F] Z
  let D := L.comap A.subtype
  let q := D.liftQ f hk.ge
  refine LinearEquiv.ofBijective q ⟨?_, ?_⟩
  · exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' D f hk.symm)
  · intro z
    obtain ⟨x, rfl⟩ := hs z
    exact ⟨D.mkQ x, rfl⟩

theorem fixedQuotientEquiv_mkQ {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hi : (Fintype.card Y : F) ≠ 0)
    (L : Submodule F V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (a : linear_fixed_submodule Y ρ) :
    (fixedQuotientEquiv Y ρ hi L hL ((L.comap (linear_fixed_submodule Y ρ).subtype).mkQ a)).val =
      L.mkQ a.val := rfl

/-- Quotienting an invariant intersection makes the full-projection
subgroup into a complement. -/
noncomputable def split_fiber_equiv_relative_cocycles {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[F] V)
    (L : Submodule F V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let τ := quotientModuleAction ρ L hL
    {K : Subgroup E //
      Function.Surjective (SemidirectProduct.rightHom ∘ K.subtype) ∧
        (∀ y ∈ Y, SemidirectProduct.inr y ∈ K) ∧
        (∀ v : V, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K ↔ v ∈ L)} ≃
      {c : G → V ⧸ L // (∀ x y, c (x * y) = c x + τ x (c y)) ∧ ∀ y ∈ Y, c y = 0} := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let τ := quotientModuleAction ρ L hL
  let D := Multiplicative (V ⧸ L) ⋊[linearActionMulAut τ] G
  let π : E →* D := SemidirectProduct.map L.mkQ.toAddMonoidHom.toMultiplicative (MonoidHom.id G)
    (fun g => MonoidHom.ext fun x => by
      change Multiplicative.ofAdd (L.mkQ (ρ g (Multiplicative.toAdd x))) =
        Multiplicative.ofAdd (τ g (L.mkQ (Multiplicative.toAdd x)))
      rw [quotientModuleAction_mkQ])
  have hsurj : Function.Surjective π := by
    intro x
    obtain ⟨v, hv⟩ := L.mkQ_surjective (Multiplicative.toAdd x.left)
    exact ⟨⟨Multiplicative.ofAdd v, x.right⟩, SemidirectProduct.ext hv rfl⟩
  let A := {K : Subgroup E //
    Function.Surjective (SemidirectProduct.rightHom ∘ K.subtype) ∧
      (∀ y ∈ Y, SemidirectProduct.inr y ∈ K) ∧
      (∀ v : V, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K ↔ v ∈ L)}
  let B := {J : Subgroup D //
    Function.Bijective (SemidirectProduct.rightHom ∘ J.subtype) ∧
      ∀ y ∈ Y, SemidirectProduct.inr y ∈ J}
  have hker (K : A) : π.ker ≤ K.val := by
    intro x hx
    have hr : x.right = 1 := congrArg SemidirectProduct.right hx
    have hl : Multiplicative.toAdd x.left ∈ L := by
      rw [← Submodule.ker_mkQ L, LinearMap.mem_ker]
      exact congrArg (fun z : D => Multiplicative.toAdd z.left) hx
    have he : x = SemidirectProduct.inl x.left := SemidirectProduct.ext rfl hr
    exact he.symm ▸ (K.property.2.2 _).mpr hl
  have hright (x : E) : (π x).right = x.right := rfl
  let f (K : A) : B := ⟨K.val.map π, by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨z, x, hx, rfl⟩ ⟨w, y, hy, rfl⟩ he
      apply Subtype.ext
      change (π x).right = (π y).right at he
      have hh : (x * y⁻¹).right = 1 := by
        change x.right * y.right⁻¹ = 1
        rw [← hright x, ← hright y, he, mul_inv_cancel]
      have hxy : x * y⁻¹ = SemidirectProduct.inl (x * y⁻¹).left := SemidirectProduct.ext rfl hh
      have hmem : SemidirectProduct.inl (x * y⁻¹).left ∈ K.val :=
        hxy ▸ K.val.mul_mem hx (K.val.inv_mem hy)
      have hd : Multiplicative.toAdd (x * y⁻¹).left ∈ L := (K.property.2.2 _).mp hmem
      have hq : π (x * y⁻¹) = 1 := by
        apply SemidirectProduct.ext
        · exact LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ L])
        · exact hh
      exact mul_inv_eq_one.mp (by simpa only [map_mul, map_inv] using hq)
    · intro g
      obtain ⟨x, hx⟩ := K.property.1 g
      exact ⟨⟨π x.val, Subgroup.mem_map_of_mem π x.property⟩, hx⟩
    · intro y hy
      exact ⟨SemidirectProduct.inr y, K.property.2.1 y hy, by rw [SemidirectProduct.map_inr]; rfl⟩⟩
  let g (J : B) : A := ⟨J.val.comap π, by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      obtain ⟨y, hy⟩ := J.property.1.surjective x
      obtain ⟨z, hz⟩ := hsurj y.val
      have hzJ : π z ∈ J.val := hz.symm ▸ y.property
      exact ⟨⟨z, hzJ⟩, (hright z).symm.trans ((congrArg SemidirectProduct.right hz).trans hy)⟩
    · intro y hy
      change π (SemidirectProduct.inr y) ∈ J.val
      rw [SemidirectProduct.map_inr]
      exact J.property.2 y hy
    · intro v
      constructor
      · intro hv
        have h := J.property.1.injective (a₁ := ⟨π (SemidirectProduct.inl (Multiplicative.ofAdd v)), hv⟩)
          (a₂ := ⟨1, J.val.one_mem⟩) rfl
        have hx := congrArg (fun x : J.val => Multiplicative.toAdd x.val.left) h
        exact (Submodule.ker_mkQ L) ▸ (LinearMap.mem_ker.mpr hx)
      · intro hv
        change π (SemidirectProduct.inl (Multiplicative.ofAdd v)) ∈ J.val
        have hx : L.mkQ v = 0 := LinearMap.mem_ker.mp ((Submodule.ker_mkQ L).symm ▸ hv)
        rw [show π (SemidirectProduct.inl (Multiplicative.ofAdd v)) = 1 from SemidirectProduct.ext hx rfl]
        exact J.val.one_mem⟩
  let e : A ≃ B :=
    { toFun := f
      invFun := g
      left_inv := fun K => Subtype.ext (Subgroup.comap_map_eq_self (hker K))
      right_inv := fun J => Subtype.ext (Subgroup.map_comap_eq_self_of_surjective hsurj J.val) }
  exact e.trans (splitComplementsEquivCocycles Y τ)

/-- For a normal bottom, the ambient action restricts to its fixed space. -/
def linearFixedAction {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (Y : Subgroup G) [Y.Normal] (ρ : G →* V ≃ₗ[F] V) :
    G →* linear_fixed_submodule Y ρ ≃ₗ[F] linear_fixed_submodule Y ρ := by
  let A := linear_fixed_submodule Y ρ
  have stable (g : G) (v : A) : ρ g v.val ∈ A := by
    intro y hy
    have hh := v.property (g⁻¹ * y * g) ((inferInstance : Y.Normal).conj_mem' y hy g)
    calc
      ρ y (ρ g v.val) = ρ (y * g) v.val := by rw [map_mul, LinearEquiv.mul_apply]
      _ = ρ g (ρ (g⁻¹ * y * g) v.val) := by
        rw [← LinearEquiv.mul_apply, ← map_mul]
        simp [← mul_assoc]
      _ = ρ g v.val := by rw [hh]
  let e (g : G) : A ≃ₗ[F] A :=
    { toFun := fun v => ⟨ρ g v.val, stable g v⟩
      invFun := fun v => ⟨ρ g⁻¹ v.val, stable g⁻¹ v⟩
      left_inv := fun v => Subtype.ext (by
        change ρ g⁻¹ (ρ g v.val) = v.val
        rw [map_inv]
        exact (ρ g).symm_apply_apply _)
      right_inv := fun v => Subtype.ext (by
        change ρ g (ρ g⁻¹ v.val) = v.val
        rw [map_inv]
        exact (ρ g).apply_symm_apply _)
      map_add' := fun x y => Subtype.ext ((ρ g).map_add x.val y.val)
      map_smul' := fun a x => Subtype.ext ((ρ g).map_smul a x.val) }
  exact
    { toFun := e
      map_one' := LinearEquiv.ext fun v => Subtype.ext (by change ρ 1 v.val = v.val; simp)
      map_mul' := fun g h => LinearEquiv.ext fun v => Subtype.ext (by
        change ρ (g * h) v.val = ρ g (ρ h v.val)
        rw [map_mul, LinearEquiv.mul_apply]) }

/-- The ambient action on the bottom-fixed space descends to the quotient. -/
noncomputable def quotientFixedAction {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (Y : Subgroup G) [Y.Normal] (ρ : G →* V ≃ₗ[F] V) :
    (G ⧸ Y) →* linear_fixed_submodule Y ρ ≃ₗ[F] linear_fixed_submodule Y ρ :=
  (QuotientGroup.mk' Y).liftOfSurjective (QuotientGroup.mk'_surjective Y)
    ⟨linearFixedAction Y ρ, fun y hy => LinearEquiv.ext fun v => Subtype.ext
      (v.property y ((QuotientGroup.ker_mk' Y) ▸ hy))⟩

theorem quotientFixedAction_mk {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Y.Normal]
    (ρ : G →* V ≃ₗ[F] V) (x : G) (v : linear_fixed_submodule Y ρ) :
    (quotientFixedAction Y ρ (QuotientGroup.mk' Y x) v).val = ρ x v.val := by
  have h : quotientFixedAction Y ρ (QuotientGroup.mk' Y x) = linearFixedAction Y ρ x := by
    unfold quotientFixedAction
    exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  rw [h]
  rfl

/-- Relative cocycles over a normal bottom are exactly the quotient
cocycles taking values in the bottom-fixed submodule. -/
noncomputable def relative_cocycles_equiv_quotient_fixed {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Y.Normal] (ρ : G →* V ≃ₗ[F] V) :
    let A := linear_fixed_submodule Y ρ
    let τ := quotientFixedAction Y ρ
    {c : G → V // (∀ x y, c (x * y) = c x + ρ x (c y)) ∧ ∀ y ∈ Y, c y = 0} ≃
      {c : G ⧸ Y → A // ∀ x y, c (x * y) = c x + τ x (c y)} := by
  let A := linear_fixed_submodule Y ρ
  let τ := quotientFixedAction Y ρ
  let C := {c : G → V // (∀ x y, c (x * y) = c x + ρ x (c y)) ∧ ∀ y ∈ Y, c y = 0}
  let D := {c : G ⧸ Y → A // ∀ x y, c (x * y) = c x + τ x (c y)}
  have hfix (c : C) (x : G) : c.val x ∈ A := by
    intro y hy
    have h := c.property.1 y x
    rw [c.property.2 y hy, zero_add] at h
    have hy' := (inferInstance : Y.Normal).conj_mem' y hy x
    have hs := c.property.1 x (x⁻¹ * y * x)
    rw [c.property.2 _ hy', map_zero, add_zero] at hs
    rw [← h, ← hs]
    group
  let f₀ (c : C) : G ⧸ Y → A :=
    Quotient.lift (fun x => ⟨c.val x, hfix c x⟩) (by
      intro x y h
      change QuotientGroup.leftRel Y x y at h
      rw [QuotientGroup.leftRel_apply] at h
      apply Subtype.ext
      have hh := c.property.1 x (x⁻¹ * y)
      rw [mul_inv_cancel_left, c.property.2 _ h, map_zero, add_zero] at hh
      exact hh.symm)
  let f (c : C) : D := ⟨f₀ c, by
    intro x y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Y x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective Y y
    apply Subtype.ext
    rw [← map_mul, Submodule.coe_add, quotientFixedAction_mk]
    exact c.property.1 x y⟩
  let g (c : D) : C := ⟨fun x => (c.val (QuotientGroup.mk' Y x)).val, by
    constructor
    · intro x y
      change (c.val (QuotientGroup.mk' Y (x * y))).val =
        (c.val (QuotientGroup.mk' Y x)).val + ρ x (c.val (QuotientGroup.mk' Y y)).val
      rw [map_mul, c.property, Submodule.coe_add, quotientFixedAction_mk]
    · intro y hy
      change (c.val (QuotientGroup.mk' Y y)).val = 0
      have hY : QuotientGroup.mk' Y y = 1 := QuotientGroup.eq_one_iff y |>.mpr hy
      rw [hY]
      have h := c.property 1 1
      rw [one_mul, map_one] at h
      have he : c.val 1 = c.val 1 + c.val 1 := h
      exact congrArg Subtype.val (add_left_cancel ((add_zero (c.val 1)).trans he)).symm⟩
  refine ⟨f, g, fun _ => rfl, ?_⟩
  intro c
  apply Subtype.ext
  funext x
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Y x
  rfl

/-- The full-projection fiber over a normal bottom is determined by the
quotient action on the fixed part of the coefficient quotient. -/
noncomputable def split_fiber_equiv_quotient_fixed_cocycles {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V]
    (Y : Subgroup G) [Y.Normal] (ρ : G →* V ≃ₗ[F] V)
    (L : Submodule F V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let τ := quotientModuleAction ρ L hL
    let A := linear_fixed_submodule Y τ
    let σ := quotientFixedAction Y τ
    {K : Subgroup E //
      Function.Surjective (SemidirectProduct.rightHom ∘ K.subtype) ∧
        (∀ y ∈ Y, SemidirectProduct.inr y ∈ K) ∧
        (∀ v : V, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K ↔ v ∈ L)} ≃
      {c : G ⧸ Y → A // ∀ x y, c (x * y) = c x + σ x (c y)} :=
  (split_fiber_equiv_relative_cocycles Y ρ L hL).trans
    (relative_cocycles_equiv_quotient_fixed Y (quotientModuleAction ρ L hL))

/-- An intertwining equivalence of coefficient modules preserves cocycles. -/
def cocycle_equiv_of_intertwines {G F V W : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (ρ : G →* V ≃ₗ[F] V) (σ : G →* W ≃ₗ[F] W) (e : V ≃ₗ[F] W)
    (he : ∀ g v, e (ρ g v) = σ g (e v)) :
    {c : G → V // ∀ x y, c (x * y) = c x + ρ x (c y)} ≃
      {c : G → W // ∀ x y, c (x * y) = c x + σ x (c y)} where
  toFun c := ⟨fun g => e (c.val g), by
    intro x y
    change e (c.val (x * y)) = e (c.val x) + σ x (e (c.val y))
    rw [c.property, map_add, he]⟩
  invFun c := ⟨fun g => e.symm (c.val g), by
    intro x y
    apply e.injective
    change e (e.symm (c.val (x * y))) = e (e.symm (c.val x) + ρ x (e.symm (c.val y)))
    rw [e.apply_symm_apply, map_add, he, e.apply_symm_apply, e.apply_symm_apply, c.property]⟩
  left_inv c := Subtype.ext (funext fun g => e.symm_apply_apply (c.val g))
  right_inv c := Subtype.ext (funext fun g => e.apply_symm_apply (c.val g))

/-- The kernel intersection inside the fixed space is invariant for the
action of the bottom quotient. -/
theorem fixedIntersection_invariant {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Y.Normal]
    (ρ : G →* V ≃ₗ[F] V) (L : Submodule F V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (g : G ⧸ Y) (a : linear_fixed_submodule Y ρ)
    (ha : a ∈ L.comap (linear_fixed_submodule Y ρ).subtype) :
    quotientFixedAction Y ρ g a ∈ L.comap (linear_fixed_submodule Y ρ).subtype := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Y g
  change (quotientFixedAction Y ρ (QuotientGroup.mk' Y g) a).val ∈ L
  rw [quotientFixedAction_mk]
  exact hL g a.val ha

/-- The fixed-space comparison preserves the action of the bottom quotient. -/
theorem fixedQuotientEquiv_intertwines {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Y.Normal] [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hi : (Fintype.card Y : F) ≠ 0)
    (L : Submodule F V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) :
    let A := linear_fixed_submodule Y ρ
    let D := L.comap A.subtype
    let σ := quotientModuleAction (quotientFixedAction Y ρ) D (fixedIntersection_invariant Y ρ L hL)
    let τ := quotientFixedAction Y (quotientModuleAction ρ L hL)
    let e := fixedQuotientEquiv Y ρ hi L hL
    ∀ g a, e (σ g a) = τ g (e a) := by
  dsimp only
  intro g a
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Y g
  obtain ⟨a, rfl⟩ := (L.comap (linear_fixed_submodule Y ρ).subtype).mkQ_surjective a
  apply Subtype.ext
  rw [quotientModuleAction_mkQ, fixedQuotientEquiv_mkQ, quotientFixedAction_mk,
    quotientFixedAction_mk, fixedQuotientEquiv_mkQ, quotientModuleAction_mkQ]

/-- The full-projection fiber can be computed using only the quotient of
the original fixed space by the fixed part of the kernel intersection. -/
noncomputable def split_fiber_equiv_fixed_space_quotient_cocycles {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V]
    (Y : Subgroup G) [Y.Normal] [Fintype Y] (ρ : G →* V ≃ₗ[F] V)
    (hi : (Fintype.card Y : F) ≠ 0)
    (L : Submodule F V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let A := linear_fixed_submodule Y ρ
    let D := L.comap A.subtype
    let σ := quotientModuleAction (quotientFixedAction Y ρ) D (fixedIntersection_invariant Y ρ L hL)
    {K : Subgroup E //
      Function.Surjective (SemidirectProduct.rightHom ∘ K.subtype) ∧
        (∀ y ∈ Y, SemidirectProduct.inr y ∈ K) ∧
        (∀ v : V, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K ↔ v ∈ L)} ≃
      {c : G ⧸ Y → A ⧸ D // ∀ x y, c (x * y) = c x + σ x (c y)} :=
  (split_fiber_equiv_quotient_fixed_cocycles Y ρ L hL).trans
    (cocycle_equiv_of_intertwines _ _ (fixedQuotientEquiv Y ρ hi L hL)
      (fixedQuotientEquiv_intertwines Y ρ hi L hL)).symm

/-- The image of an invariant submodule in an invariant quotient is invariant. -/
theorem invariant_map_mkQ {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (ρ : G →* V ≃ₗ[F] V)
    (M D : Submodule F V) (hM : ∀ g, ∀ v ∈ M, ρ g v ∈ M)
    (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    ∀ g, ∀ v ∈ D.map M.mkQ, quotientModuleAction ρ M hM g v ∈ D.map M.mkQ := by
  intro g v hv
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
  rw [quotientModuleAction_mkQ]
  exact Submodule.mem_map.mpr ⟨ρ g x, hD g x hx, rfl⟩

/-- Removing an invariant subspace already contained in the intersection
leaves the resulting coefficient action equivariantly isomorphic. -/
theorem quotientQuotientEquiv_intertwines {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (ρ : G →* V ≃ₗ[F] V)
    (M D : Submodule F V) (hMD : M ≤ D) (hM : ∀ g, ∀ v ∈ M, ρ g v ∈ M)
    (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    let τ := quotientModuleAction ρ M hM
    let σ := quotientModuleAction τ (D.map M.mkQ) (invariant_map_mkQ ρ M D hM hD)
    let e := Submodule.quotientQuotientEquivQuotient M D hMD
    ∀ g v, e (σ g v) = quotientModuleAction ρ D hD g (e v) := by
  dsimp only
  intro g v
  obtain ⟨x, rfl⟩ := (D.map M.mkQ).mkQ_surjective v
  obtain ⟨x, rfl⟩ := M.mkQ_surjective x
  rw [quotientModuleAction_mkQ, quotientModuleAction_mkQ]
  rfl

/-- The range of the averaging projection is exactly the bottom-fixed space. -/
theorem subgroup_average_range {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hi : (Fintype.card Y : F) ≠ 0) :
    (subgroup_average Y ρ).range = linear_fixed_submodule Y ρ := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩ y hy
    exact subgroup_average_fixed Y ρ x ⟨y, hy⟩
  · intro hv
    exact ⟨v, subgroup_average_eq_self_of_fixed Y ρ hi v (fun y => hv y y.property)⟩

/-- Fixed and moving intersections determine an invariant subspace, and
its dimension is the sum of their dimensions. -/
theorem invariant_submodule_fixed_moving_finrank {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hi : (Fintype.card Y : F) ≠ 0)
    (L : Submodule F V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) :
    let A := linear_fixed_submodule Y ρ
    let U := (subgroup_average Y ρ).ker
    L = (L ⊓ A) ⊔ (L ⊓ U) ∧
      Module.finrank F L =
        Module.finrank F (L.comap A.subtype) + Module.finrank F (L.comap U.subtype) := by
  dsimp only
  let A := linear_fixed_submodule Y ρ
  let U := (subgroup_average Y ρ).ker
  have h := invariant_submodule_eq_fixed_sup_moving Y ρ hi L hL
  dsimp only at h
  rw [subgroup_average_range Y ρ hi] at h
  have hd : Disjoint (L ⊓ A) (L ⊓ U) :=
    h.2.mono inf_le_right inf_le_right
  refine ⟨h.1, ?_⟩
  have hf := Submodule.finrank_sup_add_finrank_inf_eq (L ⊓ A) (L ⊓ U)
  rw [hd.eq_bot, finrank_bot, add_zero, ← h.1] at hf
  rw [hf]
  congr 1
  · exact (Submodule.comapSubtypeEquivOfLe (show L ⊓ A ≤ A from inf_le_right)).finrank_eq.symm.trans
      (by rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq])
  · exact (Submodule.comapSubtypeEquivOfLe (show L ⊓ U ≤ U from inf_le_right)).finrank_eq.symm.trans
      (by rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq])

/-- An iterated quotient remembers the original intersection when the
first subspace lies inside it. -/
theorem quotient_intersection_injective {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (M : Submodule F V) :
    Function.Injective (fun D : {D : Submodule F V // M ≤ D} => D.val.map M.mkQ) := by
  intro D E he
  change D.val.map M.mkQ = E.val.map M.mkQ at he
  apply Subtype.ext
  have hD : M.mkQ.ker ≤ D.val := by rw [Submodule.ker_mkQ]; exact D.property
  have hE : M.mkQ.ker ≤ E.val := by rw [Submodule.ker_mkQ]; exact E.property
  rw [← Submodule.comap_map_eq_self hD, ← Submodule.comap_map_eq_self hE, he]

/-- The dimension of a quotient intersection is its original dimension
minus the dimension factored out, expressed additively. -/
theorem finrank_map_mkQ_add {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (M D : Submodule F V) (hMD : M ≤ D) :
    Module.finrank F (D.map M.mkQ) + Module.finrank F M = Module.finrank F D := by
  have h₁ := (D.map M.mkQ).finrank_quotient_add_finrank
  have h₂ := M.finrank_quotient_add_finrank
  have h₃ := D.finrank_quotient_add_finrank
  rw [(Submodule.quotientQuotientEquivQuotient M D hMD).finrank_eq] at h₁
  omega

/-- The fixed span removed from the first quotient can be replaced by a
padding space. The two quotient intersections and the padding then have
the original relative dimension. -/
theorem fixed_moving_intersection_relative_finrank {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hi : (Fintype.card Y : F) ≠ 0)
    (L D : Submodule F V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hD : ∀ y ∈ Y, ∀ v ∈ D, ρ y v ∈ D) (hLD : L ≤ D)
    (M : Submodule F (linear_fixed_submodule Y ρ))
    (hLM : L.comap (linear_fixed_submodule Y ρ).subtype ≤ M)
    (hMD : M ≤ D.comap (linear_fixed_submodule Y ρ).subtype) :
    let A := linear_fixed_submodule Y ρ
    let U := (subgroup_average Y ρ).ker
    let Lₐ := L.comap A.subtype
    let Lᵤ := L.comap U.subtype
    let Dₐ := D.comap A.subtype
    let Dᵤ := D.comap U.subtype
    Module.finrank F (Dₐ.map M.mkQ) +
      Module.finrank F (M ⧸ Lₐ.comap M.subtype) +
      Module.finrank F (Dᵤ.map Lᵤ.mkQ) + Module.finrank F L = Module.finrank F D := by
  dsimp only
  let A := linear_fixed_submodule Y ρ
  let U := (subgroup_average Y ρ).ker
  have h₁ := (invariant_submodule_fixed_moving_finrank Y ρ hi L hL).2
  have h₂ := (invariant_submodule_fixed_moving_finrank Y ρ hi D hD).2
  have h₃ := finrank_map_mkQ_add M (D.comap A.subtype) hMD
  have h₄ := finrank_map_mkQ_add (L.comap U.subtype) (D.comap U.subtype) (Submodule.comap_mono hLD)
  have h₅ := ((L.comap A.subtype).comap M.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hLM).finrank_eq] at h₅
  dsimp [A, U] at h₃ h₄ h₅
  omega

/-- The two quotient coordinates distinguish invariant intersections.
The fixed coordinate may be shortened by a common intermediate space. -/
theorem fixed_moving_intersection_injective {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hi : (Fintype.card Y : F) ≠ 0)
    (L : Submodule F V) (M : Submodule F (linear_fixed_submodule Y ρ)) :
    let A := linear_fixed_submodule Y ρ
    let U := (subgroup_average Y ρ).ker
    Function.Injective (fun D : {D : Submodule F V // L ≤ D ∧ M ≤ D.comap A.subtype ∧
        ∀ y ∈ Y, ∀ v ∈ D, ρ y v ∈ D} =>
      ((D.val.comap A.subtype).map M.mkQ,
        (D.val.comap U.subtype).map (L.comap U.subtype).mkQ)) := by
  dsimp only
  intro D E he
  let A := linear_fixed_submodule Y ρ
  let U := (subgroup_average Y ρ).ker
  have ha : D.val.comap A.subtype = E.val.comap A.subtype := by
    exact congrArg Subtype.val (quotient_intersection_injective M
      (a₁ := ⟨_, D.property.2.1⟩) (a₂ := ⟨_, E.property.2.1⟩) (congrArg Prod.fst he))
  have hu : D.val.comap U.subtype = E.val.comap U.subtype := by
    exact congrArg Subtype.val (quotient_intersection_injective (L.comap U.subtype)
      (a₁ := ⟨_, Submodule.comap_mono D.property.1⟩)
      (a₂ := ⟨_, Submodule.comap_mono E.property.1⟩) (congrArg Prod.snd he))
  have hA := congrArg (Submodule.map A.subtype) ha
  have hU := congrArg (Submodule.map U.subtype) hu
  rw [Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype] at hA hU
  rw [inf_comm A D.val, inf_comm A E.val] at hA
  rw [inf_comm U D.val, inf_comm U E.val] at hU
  have hd := (invariant_submodule_eq_fixed_sup_moving Y ρ hi D.val D.property.2.2).1
  have hw := (invariant_submodule_eq_fixed_sup_moving Y ρ hi E.val E.property.2.2).1
  rw [subgroup_average_range Y ρ hi] at hd hw
  exact Subtype.ext (hd.trans ((congrArg₂ (· ⊔ ·) hA hU).trans hw.symm))

/-- The smallest invariant subspace containing a given bottom subspace. -/
def invariantSpan {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) (L : Submodule F V) : Submodule F V :=
  sInf {D | L ≤ D ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}

theorem le_invariantSpan {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) (L : Submodule F V) : L ≤ invariantSpan ρ L :=
  le_sInf fun _ h => h.1

theorem invariantSpan_le {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) {L D : Submodule F V} (hLD : L ≤ D)
    (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) : invariantSpan ρ L ≤ D :=
  sInf_le (show D ∈ {D | L ≤ D ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D} from ⟨hLD, hD⟩)

theorem invariantSpan_invariant {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) (L : Submodule F V) :
    ∀ g, ∀ v ∈ invariantSpan ρ L, ρ g v ∈ invariantSpan ρ L := by
  intro g v hv
  apply Submodule.mem_sInf.mpr
  intro D hD
  exact hD.2 g v (Submodule.mem_sInf.mp hv D hD)

/-- All full-projection intersections contain the same invariant span
of the fixed part of the bottom. -/
theorem fixedBottom_invariantSpan_le {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Y.Normal]
    (ρ : G →* V ≃ₗ[F] V) {L D : Submodule F V} (hLD : L ≤ D)
    (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    let A := linear_fixed_submodule Y ρ
    invariantSpan (quotientFixedAction Y ρ) (L.comap A.subtype) ≤ D.comap A.subtype :=
  invariantSpan_le _ (Submodule.comap_mono hLD) (fixedIntersection_invariant Y ρ D hD)

/-- A product submodule has the sum of the dimensions of its coordinates. -/
theorem finrank_submodule_product {F V W : Type*} [Field F] [AddCommGroup V]
    [AddCommGroup W] [Module F V] [Module F W] [Module.Finite F V] [Module.Finite F W]
    (D : Submodule F V) (E : Submodule F W) :
    Module.finrank F (D.prod E) = Module.finrank F D + Module.finrank F E := by
  let e : D.prod E ≃ₗ[F] D × E :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

/-- Keep each quotient intersection and take the whole central padding. -/
def comparisonIntersection {F A P U : Type*} [Field F]
    [AddCommGroup A] [AddCommGroup P] [AddCommGroup U]
    [Module F A] [Module F P] [Module F U]
    (D : Submodule F A × Submodule F U) : Submodule F (A × (P × U)) :=
  D.1.prod ((⊤ : Submodule F P).prod D.2)

theorem comparisonIntersection_injective {F A P U : Type*} [Field F]
    [AddCommGroup A] [AddCommGroup P] [AddCommGroup U]
    [Module F A] [Module F P] [Module F U] :
    Function.Injective (comparisonIntersection (F := F) (A := A) (P := P) (U := U)) := by
  intro D E he
  apply Prod.ext
  · have h := congrArg (Submodule.map (LinearMap.fst F A (P × U))) he
    simpa only [comparisonIntersection, Submodule.prod_map_fst] using h
  · have h := congrArg (fun S : Submodule F (A × (P × U)) =>
      (S.map (LinearMap.snd F A (P × U))).map (LinearMap.snd F P U)) he
    simpa only [comparisonIntersection, Submodule.prod_map_snd] using h

theorem comparisonIntersection_finrank {F A P U : Type*} [Field F]
    [AddCommGroup A] [AddCommGroup P] [AddCommGroup U]
    [Module F A] [Module F P] [Module F U]
    [Module.Finite F A] [Module.Finite F P] [Module.Finite F U]
    (D : Submodule F A × Submodule F U) :
    Module.finrank F (comparisonIntersection (P := P) D) =
      Module.finrank F D.1 + Module.finrank F P + Module.finrank F D.2 := by
  rw [comparisonIntersection, finrank_submodule_product, finrank_submodule_product,
    finrank_top, add_assoc]

/-- Extend an action to a product by letting it act trivially on the
second factor. -/
def actionWithTrivialFactor {G F A P : Type*} [Group G] [Field F]
    [AddCommGroup A] [AddCommGroup P] [Module F A] [Module F P]
    (ρ : G →* A ≃ₗ[F] A) : G →* (A × P) ≃ₗ[F] (A × P) where
  toFun g := (ρ g).prodCongr (LinearEquiv.refl F P)
  map_one' := by
    ext x
    · change (ρ 1) x.1 = x.1
      rw [map_one]
      rfl
    · rfl
  map_mul' g h := by
    ext x
    · change ρ (g * h) x.1 = ρ g (ρ h x.1)
      rw [map_mul, LinearEquiv.mul_apply]
    · rfl

theorem actionWithTrivialFactor_apply {G F A P : Type*} [Group G] [Field F]
    [AddCommGroup A] [AddCommGroup P] [Module F A] [Module F P]
    (ρ : G →* A ≃ₗ[F] A) (g : G) (x : A × P) :
    actionWithTrivialFactor ρ g x = (ρ g x.1, x.2) := rfl

theorem prod_invariant_actionWithTrivialFactor {G F A P : Type*} [Group G] [Field F]
    [AddCommGroup A] [AddCommGroup P] [Module F A] [Module F P]
    (ρ : G →* A ≃ₗ[F] A) (D : Submodule F A) (E : Submodule F P)
    (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    ∀ g, ∀ v ∈ D.prod E, actionWithTrivialFactor ρ g v ∈ D.prod E :=
  fun g v hv => ⟨hD g v.1 hv.1, hv.2⟩

/-- Include the first coordinate in the quotient by a product submodule. -/
def quotientProductInl {F A P : Type*} [Field F] [AddCommGroup A] [AddCommGroup P]
    [Module F A] [Module F P] (D : Submodule F A) (E : Submodule F P) :
    (A ⧸ D) →ₗ[F] ((A × P) ⧸ D.prod E) :=
  D.mapQ (D.prod E) (LinearMap.inl F A P) (fun _ hx => ⟨hx, E.zero_mem⟩)

theorem quotientProductInl_injective {F A P : Type*} [Field F]
    [AddCommGroup A] [AddCommGroup P] [Module F A] [Module F P]
    (D : Submodule F A) (E : Submodule F P) :
    Function.Injective (quotientProductInl D E) := by
  let f := (D.prod E).mapQ D (LinearMap.fst F A P) (fun _ hx => hx.1)
  apply Function.LeftInverse.injective (g := f)
  intro x
  obtain ⟨x, rfl⟩ := D.mkQ_surjective x
  rfl

theorem quotientProductInl_intertwines {G F A P : Type*} [Group G] [Field F]
    [AddCommGroup A] [AddCommGroup P] [Module F A] [Module F P]
    (ρ : G →* A ≃ₗ[F] A) (D : Submodule F A) (E : Submodule F P)
    (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    let σ := quotientModuleAction ρ D hD
    let τ := quotientModuleAction (actionWithTrivialFactor ρ) (D.prod E)
      (prod_invariant_actionWithTrivialFactor ρ D E hD)
    ∀ g v, quotientProductInl D E (σ g v) = τ g (quotientProductInl D E v) := by
  dsimp only
  intro g v
  obtain ⟨v, rfl⟩ := D.mkQ_surjective v
  rfl

/-- An injective equivariant linear map induces an injection of cocycles. -/
def cocycle_embedding_of_intertwines {G F V W : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (ρ : G →* V ≃ₗ[F] V) (σ : G →* W ≃ₗ[F] W) (f : V →ₗ[F] W)
    (hf : Function.Injective f) (he : ∀ g v, f (ρ g v) = σ g (f v)) :
    {c : G → V // ∀ x y, c (x * y) = c x + ρ x (c y)} ↪
      {c : G → W // ∀ x y, c (x * y) = c x + σ x (c y)} where
  toFun c := ⟨fun g => f (c.val g), by
    intro x y
    change f (c.val (x * y)) = f (c.val x) + σ x (f (c.val y))
    rw [c.property, map_add, he]⟩
  inj' := by
    intro c d h
    exact Subtype.ext (funext fun g => hf (congrFun (congrArg Subtype.val h) g))

/-- Requiring a cocycle to vanish on the trivial subgroup is redundant. -/
def cocycle_equiv_relative_bot {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (ρ : G →* V ≃ₗ[F] V) :
    {c : G → V // ∀ x y, c (x * y) = c x + ρ x (c y)} ≃
      {c : G → V // (∀ x y, c (x * y) = c x + ρ x (c y)) ∧
        ∀ x ∈ (⊥ : Subgroup G), c x = 0} where
  toFun c := ⟨c.val, c.property, fun x hx => by
    have h := c.property 1 1
    rw [one_mul, map_one] at h
    change c.val 1 = c.val 1 + c.val 1 at h
    rw [Subgroup.mem_bot.mp hx]
    exact (add_left_cancel ((add_zero (c.val 1)).trans h)).symm⟩
  invFun c := ⟨c.val, c.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 450000 in
/-- Adding a trivial factor preserves an injection of full-projection
fibers when the corresponding intersection is taken in each coordinate. -/
noncomputable def cocycle_embedding_comparison_fiber {G F A P : Type*} [Group G] [Field F]
    [AddCommGroup A] [AddCommGroup P] [Module F A] [Module F P]
    (ρ : G →* A ≃ₗ[F] A) (D : Submodule F A) (E : Submodule F P)
    (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    let τ := quotientModuleAction ρ D hD
    let B := Multiplicative (A × P) ⋊[linearActionMulAut (actionWithTrivialFactor ρ)] G
    {c : G → A ⧸ D // ∀ x y, c (x * y) = c x + τ x (c y)} ↪
      {K : Subgroup B //
        Function.Surjective (SemidirectProduct.rightHom ∘ K.subtype) ∧
          (∀ y ∈ (⊥ : Subgroup G), SemidirectProduct.inr y ∈ K) ∧
          (∀ v : A × P, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K ↔ v ∈ D.prod E)} := by
  let α : G →* (A × P) ≃ₗ[F] (A × P) := actionWithTrivialFactor ρ
  let hα := prod_invariant_actionWithTrivialFactor ρ D E hD
  let σ := quotientModuleAction α (D.prod E) hα
  let i := cocycle_embedding_of_intertwines (quotientModuleAction ρ D hD) σ
    (quotientProductInl D E) (quotientProductInl_injective D E)
    (quotientProductInl_intertwines ρ D E hD)
  let e := split_fiber_equiv_relative_cocycles (⊥ : Subgroup G) α (D.prod E) hα
  let j := cocycle_equiv_relative_bot σ
  exact i.trans (j.trans e.symm).toEmbedding

set_option maxHeartbeats 650000 in
/-- Each original full-projection fiber embeds in the comparison fiber,
using the invariant span of the fixed bottom in the first factor. -/
noncomputable def split_fiber_embedding_comparison {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V]
    (Y : Subgroup G) [Y.Normal] [Fintype Y] (ρ : G →* V ≃ₗ[F] V)
    (hi : (Fintype.card Y : F) ≠ 0) (L D : Submodule F V)
    (hLD : L ≤ D) (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    let A := linear_fixed_submodule Y ρ
    let U := (subgroup_average Y ρ).ker
    let Lₐ := L.comap A.subtype
    let Lᵤ := L.comap U.subtype
    let Dₐ := D.comap A.subtype
    let Dᵤ := D.comap U.subtype
    let α := quotientFixedAction Y ρ
    let M := invariantSpan α Lₐ
    let P := (M ⧸ Lₐ.comap M.subtype) × (U ⧸ Lᵤ)
    let σ := quotientModuleAction α M (invariantSpan_invariant α Lₐ)
    let B := Multiplicative ((A ⧸ M) × P) ⋊[linearActionMulAut (actionWithTrivialFactor σ)] (G ⧸ Y)
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    {K : Subgroup E //
      Function.Surjective (SemidirectProduct.rightHom ∘ K.subtype) ∧
        (∀ y ∈ Y, SemidirectProduct.inr y ∈ K) ∧
        (∀ v : V, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K ↔ v ∈ D)} ↪
      {K : Subgroup B //
        Function.Surjective (SemidirectProduct.rightHom ∘ K.subtype) ∧
          (∀ y ∈ (⊥ : Subgroup (G ⧸ Y)), SemidirectProduct.inr y ∈ K) ∧
          (∀ v : (A ⧸ M) × P, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K ↔
            v ∈ comparisonIntersection (Dₐ.map M.mkQ, Dᵤ.map Lᵤ.mkQ))} := by
  let A := linear_fixed_submodule Y ρ
  let U := (subgroup_average Y ρ).ker
  let Lₐ := L.comap A.subtype
  let Lᵤ := L.comap U.subtype
  let Dₐ := D.comap A.subtype
  let Dᵤ := D.comap U.subtype
  let α := quotientFixedAction Y ρ
  let M := invariantSpan α Lₐ
  let hM := invariantSpan_invariant α Lₐ
  let hA := fixedIntersection_invariant Y ρ D hD
  let hMD := fixedBottom_invariantSpan_le Y ρ hLD hD
  let σ := quotientModuleAction α M hM
  let e := Submodule.quotientQuotientEquivQuotient M Dₐ hMD
  let e' := cocycle_equiv_of_intertwines _ _ e
    (quotientQuotientEquiv_intertwines α M Dₐ hMD hM hA)
  exact ((split_fiber_equiv_fixed_space_quotient_cocycles Y ρ hi D hD).trans e'.symm).toEmbedding.trans
    (cocycle_embedding_comparison_fiber σ (Dₐ.map M.mkQ)
      ((⊤ : Submodule F (M ⧸ Lₐ.comap M.subtype)).prod (Dᵤ.map Lᵤ.mkQ))
      (invariant_map_mkQ α M Dₐ hM hA))

/-- The submodule obtained by intersecting a subgroup with the additive
kernel over a prime field. -/
def splitKernelIntersection {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (ρ : G →* V ≃ₗ[ZMod p] V)
    (K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) : Submodule (ZMod p) V :=
  AddSubgroup.toZModSubmodule p (K.comap SemidirectProduct.inl).toAddSubgroup

theorem mem_splitKernelIntersection {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (ρ : G →* V ≃ₗ[ZMod p] V)
    (K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) (v : V) :
    v ∈ splitKernelIntersection ρ K ↔ SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K := Iff.rfl

theorem splitKernelIntersection_invariant {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (ρ : G →* V ≃ₗ[ZMod p] V)
    (K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) (g : G)
    (hg : g ∈ K.map SemidirectProduct.rightHom) :
    ∀ v ∈ splitKernelIntersection ρ K, ρ g v ∈ splitKernelIntersection ρ K := by
  obtain ⟨x, hx, rfl⟩ := hg
  intro v hv
  rw [mem_splitKernelIntersection] at hv ⊢
  have he : x * SemidirectProduct.inl (Multiplicative.ofAdd v) * x⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd (ρ x.right v)) := by
    ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.inv_left, mul_one]
      change Multiplicative.toAdd x.left + ρ x.right v +
          ρ x.right (ρ x.right⁻¹ (-Multiplicative.toAdd x.left)) = ρ x.right v
      rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      change _ + _ + -Multiplicative.toAdd x.left = _
      abel
    · simp
  change SemidirectProduct.inl (Multiplicative.ofAdd (ρ x.right v)) ∈ K
  rw [← he]
  exact K.mul_mem (K.mul_mem hx hv) (K.inv_mem hx)

/-- The subgroup with prescribed kernel coordinate and bottom projection
when the kernel coordinate is stable under that bottom. -/
def splitCoordinateSubgroup {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[F] V) (L : Submodule F V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) :
    Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) where
  carrier := {x | Multiplicative.toAdd x.left ∈ L ∧ x.right ∈ Y}
  one_mem' := ⟨L.zero_mem, Y.one_mem⟩
  mul_mem' hx hy := ⟨L.add_mem hx.1 (hL _ hx.2 _ hy.1), Y.mul_mem hx.2 hy.2⟩
  inv_mem' hx := ⟨hL _ (Y.inv_mem hx.2) _ (L.neg_mem hx.1), Y.inv_mem hx.2⟩

/-- A subgroup projecting to the bottom and containing its section is
exactly its kernel intersection times that section. -/
theorem eq_splitCoordinateSubgroup_of_projection_eq {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G))
    (hK : K.map SemidirectProduct.rightHom = Y)
    (hY : ∀ y ∈ Y, SemidirectProduct.inr y ∈ K) :
    K = splitCoordinateSubgroup Y ρ (splitKernelIntersection ρ K)
      (fun y hy => splitKernelIntersection_invariant ρ K y (hK.symm ▸ hy)) := by
  ext x
  constructor
  · intro hx
    have hr : x.right ∈ Y := hK ▸ (show x.right ∈ K.map SemidirectProduct.rightHom from ⟨x, hx, rfl⟩)
    have hl := K.mul_mem hx (K.inv_mem (hY x.right hr))
    have he : x * (SemidirectProduct.inr x.right)⁻¹ = SemidirectProduct.inl x.left := by
      calc
        _ = (SemidirectProduct.inl x.left * SemidirectProduct.inr x.right) *
            (SemidirectProduct.inr x.right)⁻¹ :=
          congrArg (· * (SemidirectProduct.inr x.right)⁻¹)
            (SemidirectProduct.inl_left_mul_inr_right x).symm
        _ = _ := by rw [mul_assoc, mul_inv_cancel, mul_one]
    rw [he] at hl
    exact ⟨hl, hr⟩
  · intro hx
    obtain ⟨hl, hr⟩ := hx
    rw [← SemidirectProduct.inl_left_mul_inr_right x]
    exact K.mul_mem hl (hY x.right hr)

/-- The order of a coordinate subgroup is the product of its two coordinates. -/
theorem card_splitCoordinateSubgroup {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) (ρ : G →* V ≃ₗ[F] V)
    (L : Submodule F V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) :
    Nat.card (splitCoordinateSubgroup Y ρ L hL) = Nat.card L * Nat.card Y := by
  let e : splitCoordinateSubgroup Y ρ L hL ≃ L × Y :=
    { toFun := fun x => (⟨Multiplicative.toAdd x.val.left, x.property.1⟩, ⟨x.val.right, x.property.2⟩)
      invFun := fun x => ⟨⟨Multiplicative.ofAdd x.1.val, x.2.val⟩, x.1.property, x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod]

/-- The comparison product has dimension equal to that of the original
coefficient space modulo the bottom intersection. -/
theorem comparisonSpace_finrank {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hi : (Fintype.card Y : F) ≠ 0)
    (L : Submodule F V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (M : Submodule F (linear_fixed_submodule Y ρ))
    (hLM : L.comap (linear_fixed_submodule Y ρ).subtype ≤ M) :
    let A := linear_fixed_submodule Y ρ
    let U := (subgroup_average Y ρ).ker
    let Lₐ := L.comap A.subtype
    let Lᵤ := L.comap U.subtype
    Module.finrank F ((A ⧸ M) × ((M ⧸ Lₐ.comap M.subtype) × (U ⧸ Lᵤ))) =
      Module.finrank F (V ⧸ L) := by
  dsimp only
  rw [Module.finrank_prod, Module.finrank_prod]
  let A := linear_fixed_submodule Y ρ
  let U := (subgroup_average Y ρ).ker
  have h₁ := (invariant_submodule_fixed_moving_finrank Y ρ hi L hL).2
  have h₂ : Module.finrank F V = Module.finrank F A + Module.finrank F U := by
    have h := (invariant_submodule_fixed_moving_finrank Y ρ hi (⊤ : Submodule F V)
      (fun _ _ _ _ => Submodule.mem_top)).2
    change Module.finrank F (⊤ : Submodule F V) =
      Module.finrank F ((⊤ : Submodule F V).comap A.subtype) +
        Module.finrank F ((⊤ : Submodule F V).comap U.subtype) at h
    rw [Submodule.comap_top, Submodule.comap_top, finrank_top F V,
      finrank_top F A, finrank_top F U] at h
    exact h
  have h₃ := M.finrank_quotient_add_finrank
  have h₄ := ((L.comap A.subtype).comap M.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hLM).finrank_eq] at h₄
  have h₅ := (L.comap U.subtype).finrank_quotient_add_finrank
  have h₆ := L.finrank_quotient_add_finrank
  rw [← h₆, h₁] at h₂
  dsimp [A, U] at h₂ h₃ h₄ h₅
  omega

/-- A linear model of the quotient by the bottom gives a rank-preserving
injection from all subspaces containing it. -/
theorem subspace_embedding_of_quotient_equiv {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup W] [Module F W] (L : Submodule F V) (e : (V ⧸ L) ≃ₗ[F] W) :
    let f := fun D : {D : Submodule F V // L ≤ D} =>
      (D.val.map L.mkQ).map e.toLinearMap
    Function.Injective f ∧ ∀ D, Module.finrank F (f D) + Module.finrank F L = Module.finrank F D.val := by
  dsimp only
  constructor
  · intro D E he
    apply quotient_intersection_injective L
    have h := congrArg (Submodule.comap e.toLinearMap) he
    rwa [Submodule.comap_map_eq_of_injective e.injective,
      Submodule.comap_map_eq_of_injective e.injective] at h
  · intro D
    rw [LinearEquiv.finrank_map_eq]
    exact finrank_map_mkQ_add L D.val D.property

/-- The order of a subgroup is the product of its projected order and
the order of its kernel intersection. -/
theorem card_splitSubgroup {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (ρ : G →* V ≃ₗ[ZMod p] V)
    (K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) :
    Nat.card (splitKernelIntersection ρ K) * Nat.card (K.map SemidirectProduct.rightHom) = Nat.card K := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let π : E →* G := SemidirectProduct.rightHom
  let D := splitKernelIntersection ρ K
  let e : D ≃ (K ⊓ π.ker : Subgroup E) :=
    { toFun := fun v => ⟨SemidirectProduct.inl (Multiplicative.ofAdd v.val), v.property, rfl⟩
      invFun := fun x => ⟨Multiplicative.toAdd x.val.left, by
        have h : x.val.right = 1 := x.property.2
        have he : SemidirectProduct.inl x.val.left = x.val := SemidirectProduct.ext rfl h.symm
        exact he.symm ▸ x.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (SemidirectProduct.ext rfl (show x.val.right = 1 from x.property.2).symm) }
  change Nat.card D * Nat.card (K.map π) = Nat.card K
  rw [Nat.card_congr e, ← Subgroup.relIndex_ker, ← Subgroup.inf_relIndex_left K π.ker]
  simpa only [Subgroup.relIndex_bot_left] using
    (Subgroup.relIndex_mul_relIndex ⊥ (K ⊓ π.ker) K bot_le inf_le_left)

/-- Relative index separates into the ratio of kernel orders and the
relative index of the projections. -/
theorem splitSubgroup_relIndex {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (ρ : G →* V ≃ₗ[ZMod p] V)
    (B K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) (hBK : B ≤ K) :
    B.relIndex K =
      p ^ (Module.finrank (ZMod p) (splitKernelIntersection ρ K) -
        Module.finrank (ZMod p) (splitKernelIntersection ρ B)) *
        (B.map SemidirectProduct.rightHom).relIndex (K.map SemidirectProduct.rightHom) := by
  let D := splitKernelIntersection ρ B
  let E := splitKernelIntersection ρ K
  have hDE : D ≤ E := fun _ h => hBK h
  have hd := Submodule.finrank_mono hDE
  let : Fintype D := Fintype.ofFinite _
  let : Fintype E := Fintype.ofFinite _
  have hD : Nat.card D = p ^ Module.finrank (ZMod p) D := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hE : Nat.card E = p ^ Module.finrank (ZMod p) E := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hker : Nat.card D * p ^ (Module.finrank (ZMod p) E - Module.finrank (ZMod p) D) =
      Nat.card E := by
    rw [hD, hE, ← pow_add, Nat.add_sub_of_le hd]
  have hc := Subgroup.relIndex_mul_relIndex ⊥ B K bot_le hBK
  have hq := Subgroup.relIndex_mul_relIndex ⊥ (B.map SemidirectProduct.rightHom)
    (K.map SemidirectProduct.rightHom) bot_le (Subgroup.map_mono hBK)
  simp only [Subgroup.relIndex_bot_left] at hc hq
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] G) :=
    Finite.of_equiv (Multiplicative V × G) SemidirectProduct.equivProd.symm
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := B))
  rw [hc, ← card_splitSubgroup ρ B, ← card_splitSubgroup ρ K]
  change Nat.card E * Nat.card (K.map SemidirectProduct.rightHom) =
    (Nat.card D * Nat.card (B.map SemidirectProduct.rightHom)) * _
  rw [← hq, ← hker]
  ac_rfl

theorem splitCoordinateSubgroup_map_right {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) (ρ : G →* V ≃ₗ[F] V)
    (L : Submodule F V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) :
    (splitCoordinateSubgroup Y ρ L hL).map SemidirectProduct.rightHom = Y := by
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · intro hg
    exact ⟨SemidirectProduct.inr g, ⟨L.zero_mem, hg⟩, rfl⟩

theorem splitCoordinateSubgroup_kernelIntersection {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) :
    splitKernelIntersection ρ (splitCoordinateSubgroup Y ρ L hL) = L := by
  ext v
  exact ⟨fun h => h.1, fun h => ⟨h, Y.one_mem⟩⟩

/-- At prime index, an overgroup of the bottom projects either to the
bottom or to the whole quotient. -/
theorem eq_or_top_of_prime_index {G : Type*} [Group G] {Y J : Subgroup G}
    (hYJ : Y ≤ J) (hp : Y.index.Prime) : J = Y ∨ J = ⊤ := by
  have hj := (Nat.dvd_prime hp).mp (Subgroup.index_dvd_of_le hYJ)
  rcases hj with hj | hj
  · right
    exact Subgroup.index_eq_one.mp hj
  · left
    have hm := Subgroup.relIndex_mul_index hYJ
    rw [hj] at hm
    have he := Nat.eq_of_mul_eq_mul_right hp.pos (hm.trans (one_mul _).symm)
    exact le_antisymm (Subgroup.relIndex_eq_one.mp he) hYJ

/-- The subgroups in the bottom-projection branch inject into subspaces
of a linear model for the module modulo the bottom. -/
theorem bottomProjection_to_subspaces {G V W : Type*} [Group G] [AddCommGroup V] [AddCommGroup W]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Module.Finite (ZMod p) V] [Module (ZMod p) W]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (e : (V ⧸ L) ≃ₗ[ZMod p] W) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let f := fun K : {K : Subgroup E // B ≤ K ∧ K.map SemidirectProduct.rightHom = Y} =>
      ((splitKernelIntersection ρ K.val).map L.mkQ).map e.toLinearMap
    Function.Injective f ∧ ∀ K, Module.finrank (ZMod p) (f K) + Module.finrank (ZMod p) L =
      Module.finrank (ZMod p) (splitKernelIntersection ρ K.val) := by
  dsimp only
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let S := {K : Subgroup E // B ≤ K ∧ K.map SemidirectProduct.rightHom = Y}
  have hcontain (K : S) : L ≤ splitKernelIntersection ρ K.val :=
    fun v hv => K.property.1 (show SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ B from ⟨hv, Y.one_mem⟩)
  have he := subspace_embedding_of_quotient_equiv L e
  constructor
  · intro K J h
    have hi := he.1 (a₁ := ⟨_, hcontain K⟩) (a₂ := ⟨_, hcontain J⟩) h
    have hk (T : S) (y : G) (hy : y ∈ Y) : SemidirectProduct.inr y ∈ T.val :=
      T.property.1 (show SemidirectProduct.inr y ∈ B from ⟨L.zero_mem, hy⟩)
    have hK := eq_splitCoordinateSubgroup_of_projection_eq Y ρ K.val K.property.2 (hk K)
    have hJ := eq_splitCoordinateSubgroup_of_projection_eq Y ρ J.val J.property.2 (hk J)
    apply Subtype.ext
    rw [hK, hJ]
    have hd : splitKernelIntersection ρ K.val = splitKernelIntersection ρ J.val :=
      congrArg Subtype.val hi
    exact SetLike.ext fun x => by
      change Multiplicative.toAdd x.left ∈ splitKernelIntersection ρ K.val ∧ x.right ∈ Y ↔
        Multiplicative.toAdd x.left ∈ splitKernelIntersection ρ J.val ∧ x.right ∈ Y
      rw [hd]
  · intro K
    exact he.2 ⟨_, hcontain K⟩

/-- Assemble embeddings on individual fibers over an injective map of
fiber indices. -/
def embeddingOfFiberEmbeddings {S T I J : Type*} (f : S → I) (g : T → J) (i : I ↪ J)
    (e : ∀ a, {x : S // f x = a} ↪ {y : T // g y = i a}) : S ↪ T :=
  ((Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans (i.sigmaMap e)).trans
    (Equiv.sigmaFiberEquiv g).toEmbedding

theorem embeddingOfFiberEmbeddings_index {S T I J : Type*} (f : S → I) (g : T → J)
    (i : I ↪ J) (e : ∀ a, {x : S // f x = a} ↪ {y : T // g y = i a}) (x : S) :
    g (embeddingOfFiberEmbeddings f g i e x) = i (f x) :=
  (e (f x) ⟨x, rfl⟩).property

set_option maxHeartbeats 750000 in
/-- Combine the full-projection fiber embeddings while preserving the
dimension of the associated kernel intersection relative to the bottom. -/
theorem fullProjection_comparison_embedding {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (Y : Subgroup G) [Y.Normal] [Fintype Y] (ρ : G →* V ≃ₗ[ZMod p] V)
    (hi : (Fintype.card Y : ZMod p) ≠ 0) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) :
    let F := ZMod p
    let A := linear_fixed_submodule Y ρ
    let U := (subgroup_average Y ρ).ker
    let Lₐ := L.comap A.subtype
    let Lᵤ := L.comap U.subtype
    let α := quotientFixedAction Y ρ
    let M := invariantSpan α Lₐ
    let W := (A ⧸ M) × ((M ⧸ Lₐ.comap M.subtype) × (U ⧸ Lᵤ))
    let σ := quotientModuleAction α M (invariantSpan_invariant α Lₐ)
    let τ := actionWithTrivialFactor σ
    let B := splitCoordinateSubgroup Y ρ L hL
    let S := {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) //
      B ≤ K ∧ K.map SemidirectProduct.rightHom = ⊤}
    let T := {K : Subgroup (Multiplicative W ⋊[linearActionMulAut τ] (G ⧸ Y)) //
      K.map SemidirectProduct.rightHom = ⊤}
    ∃ e : S ↪ T, ∀ K,
      Module.finrank F (splitKernelIntersection τ (e K).val) + Module.finrank F L =
        Module.finrank F (splitKernelIntersection ρ K.val) := by
  let F := ZMod p
  let A := linear_fixed_submodule Y ρ
  let U := (subgroup_average Y ρ).ker
  let Lₐ := L.comap A.subtype
  let Lᵤ := L.comap U.subtype
  let α := quotientFixedAction Y ρ
  let M := invariantSpan α Lₐ
  let W := (A ⧸ M) × ((M ⧸ Lₐ.comap M.subtype) × (U ⧸ Lᵤ))
  let σ := quotientModuleAction α M (invariantSpan_invariant α Lₐ)
  let τ : (G ⧸ Y) →* W ≃ₗ[F] W := actionWithTrivialFactor σ
  let B := splitCoordinateSubgroup Y ρ L hL
  let S := {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) //
    B ≤ K ∧ K.map SemidirectProduct.rightHom = ⊤}
  let T := {K : Subgroup (Multiplicative W ⋊[linearActionMulAut τ] (G ⧸ Y)) //
    K.map SemidirectProduct.rightHom = ⊤}
  let I := {D : Submodule F V // L ≤ D ∧ M ≤ D.comap A.subtype ∧
    ∀ y ∈ Y, ∀ v ∈ D, ρ y v ∈ D}
  let f (K : S) : I := by
    let D := splitKernelIntersection ρ K.val
    have hl : L ≤ D := fun v hv =>
      K.property.1 (show SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ B from ⟨hv, Y.one_mem⟩)
    have hd (g : G) : ∀ v ∈ D, ρ g v ∈ D :=
      splitKernelIntersection_invariant ρ K.val g (by rw [K.property.2]; exact Subgroup.mem_top g)
    exact ⟨D, hl, fixedBottom_invariantSpan_le Y ρ hl hd, fun g _ => hd g⟩
  let j (D : I) : Submodule F W :=
    comparisonIntersection ((D.val.comap A.subtype).map M.mkQ, (D.val.comap U.subtype).map Lᵤ.mkQ)
  let i : I ↪ Submodule F W := ⟨j, comparisonIntersection_injective.comp
    (fixed_moving_intersection_injective Y ρ hi L M)⟩
  let g (K : T) : Submodule F W := splitKernelIntersection τ K.val
  -- Restrict the fiber index to intersections stable under the full group.
  let I' := {D : I // ∀ g, ∀ v ∈ D.val, ρ g v ∈ D.val}
  let f' (K : S) : I' := ⟨f K, fun g =>
    splitKernelIntersection_invariant ρ K.val g (by rw [K.property.2]; exact Subgroup.mem_top g)⟩
  let i' : I' ↪ Submodule F W := Function.Embedding.subtype _ |>.trans i
  have he (D : I') : {K : S // f' K = D} ↪ {K : T // g K = i' D} := by
    let E := split_fiber_embedding_comparison Y ρ hi L D.val.val D.val.property.1 D.property
    let src (K : {K : S // f' K = D}) :
        {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) //
          Function.Surjective (SemidirectProduct.rightHom ∘ K.subtype) ∧
          (∀ y ∈ Y, SemidirectProduct.inr y ∈ K) ∧
          (∀ v : V, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K ↔ v ∈ D.val.val)} := by
      refine ⟨K.val.val, ?_, ?_, ?_⟩
      · intro x
        have hx : x ∈ K.val.val.map SemidirectProduct.rightHom := by
          rw [K.val.property.2]
          exact Subgroup.mem_top x
        obtain ⟨z, hz, rfl⟩ := hx
        exact ⟨⟨z, hz⟩, rfl⟩
      · intro y hy
        exact K.val.property.1
          (show SemidirectProduct.inr y ∈ B from ⟨L.zero_mem, hy⟩)
      · intro v
        have hK : splitKernelIntersection ρ K.val.val = D.val.val :=
          congrArg (fun x : I' => x.val.val) K.property
        rw [← hK, mem_splitKernelIntersection]
    let out (K : {K : S // f' K = D}) := E (src K)
    refine ⟨fun K => ⟨⟨(out K).val, ?_⟩, ?_⟩, ?_⟩
    · apply top_unique
      intro x _
      obtain ⟨z, hz⟩ := (out K).property.1 x
      exact ⟨z.val, z.property, hz⟩
    · ext v
      exact (out K).property.2.2 v
    · intro K J h
      have hh := congrArg (fun x : {K : T // g K = i' D} => x.val.val) h
      have hs := E.injective (Subtype.ext hh)
      have hval : (src K).val = (src J).val := congrArg Subtype.val hs
      exact Subtype.ext (Subtype.ext hval)
  let e := embeddingOfFiberEmbeddings f' g i' he
  refine ⟨e, fun K => ?_⟩
  change Module.finrank F (g (e K)) + Module.finrank F L =
    Module.finrank F (splitKernelIntersection ρ K.val)
  rw [show g (e K) = i' (f' K) from embeddingOfFiberEmbeddings_index f' g i' he K]
  change Module.finrank F (j (f K)) + Module.finrank F L =
    Module.finrank F (splitKernelIntersection ρ K.val)
  rw [comparisonIntersection_finrank]
  exact fixed_moving_intersection_relative_finrank Y ρ hi L _ hL (f K).property.2.2
    (f K).property.1 M (le_invariantSpan α Lₐ) (f K).property.2.1

universe v

set_option maxHeartbeats 1600000 in
/-- For a normal bottom projection of prime index and order prime to
the module characteristic, the split interval embeds rank by rank in a
split model with trivial bottom. -/
theorem prime_quotient_split_interval_embedding {G : Type*} {V : Type v}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (Y : Subgroup G) [Y.Normal] [Fintype Y] (ρ : G →* V ≃ₗ[ZMod p] V)
    (hi : (Fintype.card Y : ZMod p) ≠ 0) (hy : Y.index.Prime)
    (L : Submodule (ZMod p) V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) :
    let F := ZMod p
    ∃ (W : Type v) (_ : AddCommGroup W) (_ : Module F W) (_ : Finite W)
      (τ : (G ⧸ Y) →* W ≃ₗ[F] W)
      (e : {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) //
        splitCoordinateSubgroup Y ρ L hL ≤ K} ↪
          Subgroup (Multiplicative W ⋊[linearActionMulAut τ] (G ⧸ Y))),
      Module.finrank F W = Module.finrank F (V ⧸ L) ∧
        ∀ K, (splitCoordinateSubgroup Y ρ L hL).relIndex K.val = Nat.card (e K) := by
  classical
  let F := ZMod p
  let A := linear_fixed_submodule Y ρ
  let U := (subgroup_average Y ρ).ker
  let Lₐ := L.comap A.subtype
  let Lᵤ := L.comap U.subtype
  let α := quotientFixedAction Y ρ
  let M := invariantSpan α Lₐ
  let W := (A ⧸ M) × ((M ⧸ Lₐ.comap M.subtype) × (U ⧸ Lᵤ))
  let σ := quotientModuleAction α M (invariantSpan_invariant α Lₐ)
  let τ : (G ⧸ Y) →* W ≃ₗ[F] W := actionWithTrivialFactor σ
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let E' := Multiplicative W ⋊[linearActionMulAut τ] (G ⧸ Y)
  let B := splitCoordinateSubgroup Y ρ L hL
  let S := {K : Subgroup E // B ≤ K}
  let π : E →* G := SemidirectProduct.rightHom
  let π' : E' →* (G ⧸ Y) := SemidirectProduct.rightHom
  let S₀ := {K : Subgroup E // B ≤ K ∧ K.map π = Y}
  let S₁ := {K : Subgroup E // B ≤ K ∧ K.map π = ⊤}
  let T₁ := {K : Subgroup E' // K.map π' = ⊤}
  have hw : Module.finrank F W = Module.finrank F (V ⧸ L) :=
    comparisonSpace_finrank Y ρ hi L hL M (le_invariantSpan α Lₐ)
  let l : (V ⧸ L) ≃ₗ[F] W := LinearEquiv.ofFinrankEq _ _ hw.symm
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Finite W := Finite.of_equiv (V ⧸ L) l.toEquiv
  let u (K : S₀) := ((splitKernelIntersection ρ K.val).map L.mkQ).map l.toLinearMap
  have hp₀ := bottomProjection_to_subspaces Y ρ L hL l
  obtain ⟨e₁, he₁⟩ := fullProjection_comparison_embedding Y ρ hi L hL
  let e₁ : S₁ ↪ T₁ := e₁
  let b₀ (K : S₀) : Subgroup E' := splitCoordinateSubgroup ⊥ τ (u K)
    (fun y hy v hv => by rwa [Subgroup.mem_bot.mp hy, map_one])
  have hb₀ (K : S₀) : (b₀ K).map π' = ⊥ := splitCoordinateSubgroup_map_right _ _ _ _
  have hk₀ (K : S₀) : splitKernelIntersection τ (b₀ K) = u K :=
    splitCoordinateSubgroup_kernelIntersection _ _ _ _
  have hY (K : S) : Y ≤ K.val.map π := by
    have hh := Subgroup.map_mono (f := π) K.property
    rw [splitCoordinateSubgroup_map_right Y ρ L hL] at hh
    exact hh
  have htop (K : S) (h : K.val.map π ≠ Y) : K.val.map π = ⊤ :=
    (eq_or_top_of_prime_index (hY K) hy).resolve_left h
  have hne : (⊥ : Subgroup (G ⧸ Y)) ≠ ⊤ := by
    intro he
    have hx : Nat.card (G ⧸ Y) = 1 := by
      rw [← Subgroup.card_top, ← he, Subgroup.card_bot]
    exact hy.ne_one (Y.index_eq_card.trans hx)
  let f (K : S) : Subgroup E' :=
    if h : K.val.map π = Y then b₀ ⟨K.val, K.property, h⟩
    else (e₁ ⟨K.val, K.property, htop K h⟩).val
  have hf : Function.Injective f := by
    intro K J h
    by_cases hK : K.val.map π = Y <;> by_cases hJ : J.val.map π = Y
    · simp only [f, dif_pos hK, dif_pos hJ] at h
      have hh := congrArg (splitKernelIntersection τ) h
      rw [hk₀, hk₀] at hh
      have hh' : (⟨K.val, K.property, hK⟩ : S₀) = ⟨J.val, J.property, hJ⟩ := hp₀.1 hh
      exact Subtype.ext (congrArg (fun x : S₀ => x.val) hh')
    · simp only [f, dif_pos hK, dif_neg hJ] at h
      exact False.elim (hne ((hb₀ _).symm.trans ((congrArg (Subgroup.map π') h).trans (e₁ _).property)))
    · simp only [f, dif_neg hK, dif_pos hJ] at h
      exact False.elim (hne ((hb₀ _).symm.trans ((congrArg (Subgroup.map π') h.symm).trans (e₁ _).property)))
    · simp only [f, dif_neg hK, dif_neg hJ] at h
      have hh := e₁.injective (Subtype.ext h)
      exact Subtype.ext (congrArg (fun x : S₁ => x.val) hh)
  refine ⟨W, inferInstance, inferInstance, inferInstance, τ, ⟨f, hf⟩, hw, fun K => ?_⟩
  have hdim : Module.finrank F (splitKernelIntersection τ (f K)) + Module.finrank F L =
      Module.finrank F (splitKernelIntersection ρ K.val) := by
    by_cases hK : K.val.map π = Y
    · let J : S₀ := ⟨K.val, K.property, hK⟩
      have hh : f K = b₀ J := dif_pos hK
      have h := congrArg (fun T : Subgroup E' => Module.finrank F (splitKernelIntersection τ T)) hh
      have h' := congrArg (fun D : Submodule F W => Module.finrank F D) (hk₀ J)
      change Module.finrank F (splitKernelIntersection τ (f K)) =
        Module.finrank F (splitKernelIntersection τ (b₀ J)) at h
      rw [h, h']
      exact hp₀.2 J
    · let J : S₁ := ⟨K.val, K.property, htop K hK⟩
      have hh : f K = (e₁ J).val := dif_neg hK
      have h := congrArg (fun T : Subgroup E' => Module.finrank F (splitKernelIntersection τ T)) hh
      change Module.finrank F (splitKernelIntersection τ (f K)) =
        Module.finrank F (splitKernelIntersection τ (e₁ J).val) at h
      rw [h]
      exact he₁ J
  have hproj : Y.relIndex (K.val.map π) = (⊥ : Subgroup (G ⧸ Y)).relIndex ((f K).map π') := by
    by_cases hK : K.val.map π = Y
    · rw [hK, Subgroup.relIndex_self]
      simp only [f, dif_pos hK, hb₀, Subgroup.relIndex_self]
    · rw [htop K hK, Subgroup.relIndex_top_right]
      simp only [f, dif_neg hK, (e₁ _).property, Subgroup.relIndex_bot_left, Subgroup.card_top]
      exact Y.index_eq_card
  have hc := splitSubgroup_relIndex τ (⊥ : Subgroup E') (f K) bot_le
  have hbot : splitKernelIntersection τ (⊥ : Subgroup E') = ⊥ := by
    ext v
    rw [mem_splitKernelIntersection, Subgroup.mem_bot, Submodule.mem_bot]
    exact ⟨fun h => congrArg (fun x : E' => Multiplicative.toAdd x.left) h, fun h => by rw [h]; rfl⟩
  change B.relIndex K.val = Nat.card (f K)
  rw [splitSubgroup_relIndex ρ B K.val K.property,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right, hproj]
  rw [hbot, finrank_bot, Nat.sub_zero, Subgroup.map_bot, Subgroup.relIndex_bot_left] at hc
  rw [← hdim, Nat.add_sub_cancel, ← hc]

/-- A prime-index bottom in a finite prime-power group is normal. -/
theorem normal_of_pgroup_index_prime {G : Type*} [Group G] [Finite G]
    {q : ℕ} [Fact q.Prime] (hG : IsPGroup q G) (Y : Subgroup G) (hy : Y.index = q) :
    Y.Normal := by
  have hq : q.Prime := Fact.out
  obtain ⟨n, hn⟩ := hG.exists_card_eq
  have hn0 : n ≠ 0 := by
    intro he
    have h := Y.index_dvd_card
    rw [hy, hn, he, pow_zero] at h
    exact hq.ne_one (Nat.dvd_one.mp h)
  apply Subgroup.normal_of_index_eq_minFac_card
  rw [hy, hn, hq.pow_minFac hn0]

/-- Every subgroup of a coprime prime-power group has invertible order
in the coefficient field. -/
theorem pgroup_subgroup_card_cast_ne_zero {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hG : IsPGroup q G)
    (hc : p.Coprime q) (Y : Subgroup G) [Fintype Y] :
    (Fintype.card Y : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := (hG.to_subgroup Y).exists_card_eq
  intro h
  have he : ((q ^ n : ℕ) : ZMod p) = 0 := by
    rw [← hn, Nat.card_eq_fintype_card]
    exact h
  exact (hp.coprime_iff_not_dvd.mp hc) (hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ _).mp he))

universe u

set_option maxHeartbeats 1700000 in
/-- An elementary abelian coprime extension with prime projected index
admits a comparison group of the exact bottom index, preserving every
relative index in its subgroup interval. -/
theorem prime_quotient_extension_interval_embedding {G : Type u} {E : Type*} {V : Type v}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q) (hc : p.Coprime q) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q)
      (W : Type v) (_ : AddCommGroup W) (_ : Module (ZMod p) W) (_ : Finite W)
      (τ : Q →* W ≃ₗ[ZMod p] W),
      let D := Multiplicative W ⋊[linearActionMulAut τ] Q
      Nat.card Q = q ∧ Nat.card D = B.index ∧
        ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
          ∀ K, Nat.card (e K) = B.relIndex K.val := by
  classical
  let F := ZMod p
  let J := B.map S.rightHom
  let P : Sylow q G := Classical.choice inferInstance
  let R := restrict_group_extension S P
  let T := (P : Subgroup G).comap S.rightHom
  let B₀ := B.subgroupOf T
  have hp : q.Prime := Fact.out
  have hpow : J.index = q ^ 1 := by rw [pow_one]; exact hi
  let : Fintype V := Fintype.ofFinite V
  have hV : Nat.card (Multiplicative V) = p ^ Module.finrank F V := by
    change Nat.card V = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hcp : q.Coprime (Nat.card (Multiplicative V)) := by
    rw [hV]
    exact hc.symm.pow_right _
  obtain ⟨s, hindex, hcoord, e, he⟩ :=
    sylow_restricted_split_interval (a := 1) S B hpow hcp P
  let C := B₀.map s.semidirectProductMulEquiv.symm.toMonoidHom
  let Y := J.subgroupOf P
  have hy : Y.index = q :=
    (restrict_index J P (sylow_transitive J hpow P)).trans hi
  let : Y.Normal := normal_of_pgroup_index_prime P.isPGroup' Y hy
  let : Fintype Y := Fintype.ofFinite Y
  have hY := pgroup_subgroup_card_cast_ne_zero P.isPGroup' hc Y
  let ρ := linearizePrimeModuleAction p s.conjAct
  let D := Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)
  let c : (Multiplicative V ⋊[s.conjAct] (P : Subgroup G)) ≃* D :=
    SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) (fun g => by
      rw [show linearActionMulAut ρ = s.conjAct from linearActionMulAut_linearizePrimeModuleAction p _]
      ext x
      rfl)
  let C' := C.map c.toMonoidHom
  let L := splitKernelIntersection ρ C'
  have hm (x : D) : x ∈ C' ↔ Multiplicative.ofAdd (Multiplicative.toAdd x.left) ∈ B.comap S.inl ∧
      x.right ∈ Y := by
    change x ∈ C.map c.toMonoidHom ↔ _
    rw [Subgroup.map_equiv_eq_comap_symm' c C]
    exact hcoord (c.symm x)
  have hyC : C'.map SemidirectProduct.rightHom = Y := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ((hm x).mp hx).2
    · intro hy'
      refine ⟨SemidirectProduct.inr y, (hm _).mpr ⟨?_, hy'⟩, rfl⟩
      exact (B.comap S.inl).one_mem
  have hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L :=
    fun y hy' => splitKernelIntersection_invariant ρ C' y (hyC.symm ▸ hy')
  have hC : C' = splitCoordinateSubgroup Y ρ L hL :=
    eq_splitCoordinateSubgroup_of_projection_eq Y ρ C' hyC
      (fun y hy' => (hm _).mpr ⟨(B.comap S.inl).one_mem, hy'⟩)
  obtain ⟨W, _, _, _, τ, f, hf, hr⟩ :=
    prime_quotient_split_interval_embedding Y ρ hY (hy.symm ▸ hp) L hL
  let Q := (P : Subgroup G) ⧸ Y
  have hQ : Nat.card Q = q := Y.index_eq_card.symm.trans hy
  let E' := Multiplicative W ⋊[linearActionMulAut τ] Q
  have hfcard : Nat.card E' = B.index := by
    have hc' : (splitCoordinateSubgroup Y ρ L hL).index = B.index := by
      rw [← hC]
      change (C.map c.toMonoidHom).index = B.index
      exact (Subgroup.index_map_equiv C c).trans hindex
    rw [← hc', ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ _ ⊤ le_top,
      splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
      Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
      Subgroup.relIndex_top_right, hy]
    have htop : splitKernelIntersection ρ (⊤ : Subgroup D) = ⊤ := by
      ext x
      simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
    rw [htop, finrank_top]
    have hW : Nat.card W = p ^ (Module.finrank F V - Module.finrank F L) := by
      let : Fintype W := Fintype.ofFinite W
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hf]
      congr 1
      have hh := L.finrank_quotient_add_finrank
      dsimp [F]
      omega
    rw [← hW, ← hQ, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
    rfl
  let e' : {K : Subgroup E // B ≤ K} ↪ {K : Subgroup D // splitCoordinateSubgroup Y ρ L hL ≤ K} :=
    { toFun := fun K => ⟨(e K).val.map c.toMonoidHom, hC ▸ Subgroup.map_mono (e K).property⟩
      inj' := by
        intro K K' hh
        exact e.injective (Subtype.ext (Subgroup.map_injective c.injective (congrArg Subtype.val hh))) }
  refine ⟨Q, inferInstance, inferInstance, W, inferInstance, inferInstance, inferInstance, τ,
    hQ, hfcard, e'.trans f, fun K => ?_⟩
  change Nat.card (f (e' K)) = B.relIndex K.val
  calc
    _ = (splitCoordinateSubgroup Y ρ L hL).relIndex (e' K).val := (hr (e' K)).symm
    _ = C'.relIndex (e' K).val := congrArg (fun D₀ : Subgroup D => D₀.relIndex (e' K).val) hC.symm
    _ = B.relIndex K.val :=
      (Subgroup.relIndex_map_map_of_injective C (e K).val c.injective).trans (he K)

/-- The comparison applies directly to a normal elementary abelian
layer when the index after quotienting by the layer is a different prime. -/
theorem elementary_normal_layer_prime_quotient_embedding {G : Type u} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] [IsMulCommutative N]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hc : p.Coprime q)
    (hN : ∀ n : N, n ^ p = 1) (hi : (H.map (QuotientGroup.mk' N)).index = q) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = H.index ∧
      ∃ e : {K : Subgroup G // H ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = H.relIndex K.val := by
  let : CommGroup N :=
    { (inferInstance : Group N) with mul_comm := isMulCommutative_iff.mp inferInstance }
  let V := Additive N
  let : Finite V := inferInstanceAs (Finite N)
  let m : Module (ZMod p) V := AddCommGroup.zmodModule (fun n => hN (Additive.toMul n))
  let : Module (ZMod p) V := m
  let mf : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let S : GroupExtension (Multiplicative V) G (G ⧸ N) :=
    { inl := N.subtype
      rightHom := QuotientGroup.mk' N
      inl_injective := Subtype.coe_injective
      range_inl_eq_ker_rightHom := (Subgroup.range_subtype N).trans (QuotientGroup.ker_mk' N).symm
      rightHom_surjective := QuotientGroup.mk'_surjective N }
  obtain ⟨Q, _, _, W, _, _, _, τ, _, hD, e, he⟩ :=
    @prime_quotient_extension_interval_embedding (G ⧸ N) G V
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      p q inferInstance inferInstance m mf S H hi hc
  exact ⟨Multiplicative W ⋊[linearActionMulAut τ] Q, inferInstance, hD, e, he⟩

/-- A prime dividing the order of an abelian minimal normal subgroup
annihilates the entire subgroup. -/
theorem abelian_minimal_normal_pow_eq_one {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    {p : ℕ} [Fact p.Prime] (hpN : p ∣ Nat.card N) (n : N) : n ^ p = 1 := by
  let : CommGroup N :=
    { (inferInstance : Group N) with mul_comm := isMulCommutative_iff.mp inferInstance }
  let f : N →* N := powMonoidHom p
  let M := f.ker.map N.subtype
  have hm : M ≤ N := by
    rintro x ⟨z, _, rfl⟩
    exact z.property
  have hn : M.Normal := by
    constructor
    intro x hx g
    obtain ⟨z, hz, rfl⟩ := hx
    let y : N := ⟨g * z.val * g⁻¹, (inferInstance : N.Normal).conj_mem z.val z.property g⟩
    refine ⟨y, ?_, rfl⟩
    change y ^ p = 1
    apply Subtype.ext
    have hz' : z.val ^ p = 1 := congrArg Subtype.val (show z ^ p = 1 from hz)
    change (MulAut.conj g z.val) ^ p = 1
    rw [← map_pow, hz', map_one]
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpN
  have hzpow : z ^ p = 1 := hz ▸ pow_orderOf_eq_one z
  have hzM : z.val ∈ M := ⟨z, hzpow, rfl⟩
  have hM : M = N := (hmin M hn hm).resolve_left (fun h => by
    have hz1 : z = 1 := Subtype.ext (Subgroup.mem_bot.mp (h ▸ hzM))
    exact (Fact.out : p.Prime).ne_one (by simpa [hz1] using hz.symm))
  have h : n.val ∈ M := hM.symm ▸ n.property
  obtain ⟨x, hx, he⟩ := h
  have hnx : x = n := Subtype.ext he
  exact hnx ▸ hx

/-- The non-prime-power case with prime projected index is covered when
the layer is a minimal normal subgroup of a solvable group. -/
theorem solvable_minimal_layer_prime_quotient_comparison {G : Type u}
    [Group G] [Finite G] [Group.IsSolvable G] (H N : Subgroup G) [N.Normal]
    (hn : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    {p a q : ℕ} [Fact p.Prime] [Fact q.Prime] (hsize : Nat.card N = p ^ a)
    (hi : (H.map (QuotientGroup.mk' N)).index = q)
    (hpow : ∀ r b : ℕ, r.Prime → H.index ≠ r ^ b) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hcomm : IsMulCommutative N := by
    apply Subgroup.commutator_self_eq_bot_iff.mp
    have hc := Group.IsSolvable.commutator_lt_of_ne_bot hn
    exact (hmin ⁅N, N⁆ inferInstance hc.le).resolve_right (ne_of_lt hc)
  let : IsMulCommutative N := hcomm
  have ha : a ≠ 0 := by
    intro he
    rw [he, pow_zero] at hsize
    exact hn (Subgroup.card_eq_one.mp hsize)
  have hpN : p ∣ Nat.card N := hsize.symm ▸ dvd_pow_self p ha
  have hc : p.Coprime q := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have he : p = q := ((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one
    have hd' : H.relIndex N ∣ p ^ a := hsize ▸ Subgroup.relIndex_dvd_card (H := H) (K := N)
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hd'
    have h := quotient_relIndex_mul N (show H ≤ (⊤ : Subgroup G) from le_top)
    rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
      Subgroup.relIndex_top_right, hi, Subgroup.relIndex_top_right, Subgroup.relIndex_top_left,
      mul_one, hb, ← he, ← pow_succ'] at h
    exact hpow p (b + 1) hp h.symm
  obtain ⟨D, _, hd, e, _⟩ := elementary_normal_layer_prime_quotient_embedding H N hc
    (abelian_minimal_normal_pow_eq_one N hmin hpN) hi
  let : Finite D := Nat.finite_of_card_ne_zero (hd.symm ▸ H.index_ne_zero_of_finite)
  exact ⟨D, inferInstance, hd, Nat.card_le_card_of_injective e e.injective⟩

/-- Two lifts with the same projection differ by the difference of
their additive coordinates. -/
theorem split_mul_inv_of_right_eq {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (ρ : G →* V ≃ₗ[F] V)
    (x z : Multiplicative V ⋊[linearActionMulAut ρ] G) (h : x.right = z.right) :
    x * z⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd
      (Multiplicative.toAdd x.left - Multiplicative.toAdd z.left)) := by
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.left_inl]
    change Multiplicative.ofAdd (Multiplicative.toAdd x.left +
      ρ x.right (ρ z.right⁻¹ (-Multiplicative.toAdd z.left))) = _
    rw [← LinearEquiv.mul_apply, ← map_mul, h, mul_inv_cancel, map_one]
    rw [sub_eq_add_neg]
    rfl
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      SemidirectProduct.right_inl, h, mul_inv_cancel]

/-- When an overgroup contains the section of a normal bottom, the
moving coordinate of each element already belongs to its kernel intersection. -/
theorem moving_coordinate_mem_splitKernelIntersection {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (Y : Subgroup G) [Y.Normal] [Fintype Y]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hi : (Fintype.card Y : ZMod p) ≠ 0)
    (K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G))
    (hY : ∀ y ∈ Y, SemidirectProduct.inr y ∈ K)
    (x : Multiplicative V ⋊[linearActionMulAut ρ] G) (hx : x ∈ K) :
    Multiplicative.toAdd x.left - subgroup_average Y ρ (Multiplicative.toAdd x.left) ∈
      splitKernelIntersection ρ K := by
  classical
  let D := splitKernelIntersection ρ K
  let v := Multiplicative.toAdd x.left
  have hd (y : Y) : ρ y.val v - v ∈ D := by
    let z := x.right⁻¹ * y.val * x.right
    have hz : z ∈ Y := (inferInstance : Y.Normal).conj_mem' y.val y.property x.right
    have he : (SemidirectProduct.inr y.val * x).right = (x * SemidirectProduct.inr z).right := by
      change y.val * x.right = x.right * (x.right⁻¹ * y.val * x.right)
      simp [← mul_assoc]
    have hm := K.mul_mem (K.mul_mem (hY y.val y.property) hx)
      (K.inv_mem (K.mul_mem hx (hY z hz)))
    rw [split_mul_inv_of_right_eq ρ _ _ he] at hm
    rw [mem_splitKernelIntersection]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, map_one, mul_one, one_mul] at hm
    exact hm
  have hs : (Fintype.card Y : ZMod p)⁻¹ • ∑ y : Y, (ρ y.val v - v) ∈ D :=
    D.smul_mem _ (D.sum_mem fun y _ => hd y)
  have he : (Fintype.card Y : ZMod p)⁻¹ • ∑ y : Y, (ρ y.val v - v) =
      subgroup_average Y ρ v - v := by
    rw [Finset.sum_sub_distrib, smul_sub, subgroup_average_apply]
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (ZMod p),
      smul_smul, inv_mul_cancel₀ hi, one_smul]
  rw [he] at hs
  have hn := D.neg_mem hs
  rwa [neg_sub] at hn

/-- Averaging followed by the quotient map gives a homomorphism to a
semidirect product on the fixed coefficient space. -/
noncomputable def splitAverageHom {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Y.Normal] [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) :
    (Multiplicative V ⋊[linearActionMulAut ρ] G) →*
      (Multiplicative (linear_fixed_submodule Y ρ) ⋊[linearActionMulAut (quotientFixedAction Y ρ)] (G ⧸ Y)) := by
  let A := linear_fixed_submodule Y ρ
  let f : V →ₗ[F] A := (subgroup_average Y ρ).codRestrict A
    (fun v y hy => subgroup_average_fixed Y ρ v ⟨y, hy⟩)
  refine SemidirectProduct.map f.toAddMonoidHom.toMultiplicative (QuotientGroup.mk' Y) ?_
  intro g
  apply MonoidHom.ext
  intro v
  apply congrArg Multiplicative.ofAdd
  apply Subtype.ext
  change subgroup_average Y ρ (ρ g (Multiplicative.toAdd v)) =
    (quotientFixedAction Y ρ (QuotientGroup.mk' Y g) (f (Multiplicative.toAdd v))).val
  rw [quotientFixedAction_mk]
  exact (subgroup_average_commutes Y ρ g _).symm

/-- The averaged image and the moving part of the kernel intersection
recover a subgroup containing the bottom section, even when the projected
index is composite. -/
theorem mem_iff_average_image_and_moving_coordinate {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (Y : Subgroup G) [Y.Normal] [Fintype Y]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hi : (Fintype.card Y : ZMod p) ≠ 0)
    (K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G))
    (hY : ∀ y ∈ Y, SemidirectProduct.inr y ∈ K)
    (x : Multiplicative V ⋊[linearActionMulAut ρ] G) :
    x ∈ K ↔ splitAverageHom Y ρ x ∈ K.map (splitAverageHom Y ρ) ∧
      Multiplicative.toAdd x.left - subgroup_average Y ρ (Multiplicative.toAdd x.left) ∈
        splitKernelIntersection ρ K := by
  let D := splitKernelIntersection ρ K
  constructor
  · intro hx
    exact ⟨⟨x, hx, rfl⟩, moving_coordinate_mem_splitKernelIntersection Y ρ hi K hY x hx⟩
  · rintro ⟨⟨y, hy, he⟩, hx⟩
    have hg : QuotientGroup.mk' Y y.right = QuotientGroup.mk' Y x.right :=
      congrArg SemidirectProduct.right he
    have hv : subgroup_average Y ρ (Multiplicative.toAdd y.left) =
        subgroup_average Y ρ (Multiplicative.toAdd x.left) :=
      congrArg (fun z => (Multiplicative.toAdd z.left).val) he
    let h := y.right⁻¹ * x.right
    have hh : h ∈ Y := by
      apply (QuotientGroup.eq_one_iff h).mp
      change QuotientGroup.mk' Y (y.right⁻¹ * x.right) = 1
      rw [map_mul, map_inv, hg, inv_mul_cancel]
    let z := y * SemidirectProduct.inr h
    have hz : z ∈ K := K.mul_mem hy (hY h hh)
    have hzr : x.right = z.right := by
      change x.right = y.right * (y.right⁻¹ * x.right)
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    have hzl : z.left = y.left := by
      simp only [z, SemidirectProduct.mul_left, SemidirectProduct.left_inr, map_one, mul_one]
    have hy' := moving_coordinate_mem_splitKernelIntersection Y ρ hi K hY y hy
    have hd : Multiplicative.toAdd x.left - Multiplicative.toAdd y.left ∈ D := by
      have h := D.sub_mem hx hy'
      rw [hv] at h
      simpa only [sub_sub_sub_cancel_right] using h
    have hxy : x * z⁻¹ ∈ K := by
      rw [split_mul_inv_of_right_eq ρ x z hzr, hzl]
      exact hd
    simpa [mul_assoc] using K.mul_mem hxy hz

/-- Above the bottom section, the averaging map has a kernel of order
equal to the bottom order times the order of the moving intersection. -/
theorem card_splitAverageImage_mul {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (Y : Subgroup G) [Y.Normal] [Fintype Y]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hi : (Fintype.card Y : ZMod p) ≠ 0)
    (K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G))
    (hY : ∀ y ∈ Y, SemidirectProduct.inr y ∈ K) :
    let U := (subgroup_average Y ρ).ker
    let D := (splitKernelIntersection ρ K).comap U.subtype
    Nat.card D * Nat.card Y * Nat.card (K.map (splitAverageHom Y ρ)) = Nat.card K := by
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let A := linear_fixed_submodule Y ρ
  let E' := Multiplicative A ⋊[linearActionMulAut (quotientFixedAction Y ρ)] (G ⧸ Y)
  let f := splitAverageHom Y ρ
  let U := (subgroup_average Y ρ).ker
  let D := (splitKernelIntersection ρ K).comap U.subtype
  have hleft (x : ↥(K ⊓ f.ker)) : subgroup_average Y ρ (Multiplicative.toAdd x.val.left) = 0 :=
    congrArg (fun z : E' => (Multiplicative.toAdd z.left).val) x.property.2
  have hright (x : ↥(K ⊓ f.ker)) : x.val.right ∈ Y :=
    (QuotientGroup.eq_one_iff x.val.right).mp (congrArg (fun z : E' => z.right) x.property.2)
  let e : (K ⊓ f.ker : Subgroup E) ≃ D × Y :=
    { toFun := fun x => (⟨⟨Multiplicative.toAdd x.val.left, hleft x⟩, by
        have h := moving_coordinate_mem_splitKernelIntersection Y ρ hi K hY x.val x.property.1
        rw [hleft x, sub_zero] at h
        exact h⟩, ⟨x.val.right, hright x⟩)
      invFun := fun x => ⟨⟨Multiplicative.ofAdd x.1.val.val, x.2.val⟩, by
        refine ⟨?_, ?_⟩
        · rw [SemidirectProduct.mk_eq_inl_mul_inr]
          exact K.mul_mem x.1.property (hY x.2.val x.2.property)
        · change f ⟨Multiplicative.ofAdd x.1.val.val, x.2.val⟩ = 1
          exact SemidirectProduct.ext
            (congrArg Multiplicative.ofAdd (Subtype.ext x.1.val.property))
            ((QuotientGroup.eq_one_iff x.2.val).mpr x.2.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card D * Nat.card Y * Nat.card (K.map f) = Nat.card K
  rw [← Nat.card_prod, ← Nat.card_congr e, ← Subgroup.relIndex_ker, ← Subgroup.inf_relIndex_left K f.ker]
  simpa only [Subgroup.relIndex_bot_left] using
    (Subgroup.relIndex_mul_relIndex ⊥ (K ⊓ f.ker) K bot_le inf_le_left)

set_option maxHeartbeats 900000 in
/-- For a split extension with bottom a section of a normal subgroup of
invertible order, the comparison works for every projected index. -/
theorem normal_section_interval_embedding {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) [Y.Normal] [Fintype Y] (ρ : G →* V ≃ₗ[ZMod p] V)
    (hi : (Fintype.card Y : ZMod p) ≠ 0) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := Y.map (SemidirectProduct.inr : G →* E)
    let A := linear_fixed_submodule Y ρ
    let U := (subgroup_average Y ρ).ker
    let E' := (Multiplicative A ⋊[linearActionMulAut (quotientFixedAction Y ρ)] (G ⧸ Y)) × Multiplicative U
    Nat.card E' = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup E',
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := Y.map (SemidirectProduct.inr : G →* E)
  let A := linear_fixed_submodule Y ρ
  let U := (subgroup_average Y ρ).ker
  let D := Multiplicative A ⋊[linearActionMulAut (quotientFixedAction Y ρ)] (G ⧸ Y)
  let E' := D × Multiplicative U
  have hc : IsCompl A U := by
    have h := invariant_submodule_eq_fixed_sup_moving Y ρ hi (⊤ : Submodule F V)
      (fun _ _ _ _ => Submodule.mem_top)
    dsimp only at h
    rw [subgroup_average_range Y ρ hi, top_inf_eq, top_inf_eq] at h
    exact ⟨h.2, codisjoint_iff.mpr h.1.symm⟩
  have hcard : Nat.card E' = B.index := by
    have h := Nat.card_congr (Submodule.prodEquivOfIsCompl A U hc).toEquiv
    rw [Nat.card_prod] at h
    change Nat.card (D × Multiplicative U) = B.index
    rw [Nat.card_prod, Nat.card_congr (SemidirectProduct.equivProd (φ := linearActionMulAut (quotientFixedAction Y ρ))),
      Nat.card_prod, split_bottom_index]
    change Nat.card A * Nat.card (G ⧸ Y) * Nat.card U = Y.index * Nat.card V
    rw [← Y.index_eq_card, ← h]
    ac_rfl
  let S := {K : Subgroup E // B ≤ K}
  let f := splitAverageHom Y ρ
  let C (K : S) := (splitKernelIntersection ρ K.val).comap U.subtype
  let M (K : S) : Subgroup (Multiplicative U) := (C K).toAddSubgroup.toSubgroup
  let e (K : S) : Subgroup E' := (K.val.map f).prod (M K)
  have he : Function.Injective e := by
    intro K J h
    have hA : K.val.map f = J.val.map f := by
      ext z
      have hh := SetLike.ext_iff.mp h (z, 1)
      change (z ∈ K.val.map f ∧ (1 : Multiplicative U) ∈ M K) ↔
        (z ∈ J.val.map f ∧ (1 : Multiplicative U) ∈ M J) at hh
      simpa only [Subgroup.one_mem, and_true] using hh
    have hU : C K = C J := by
      ext z
      have hh := SetLike.ext_iff.mp h ((1 : D), Multiplicative.ofAdd z)
      have hh' : Multiplicative.ofAdd z ∈ M K ↔ Multiplicative.ofAdd z ∈ M J := by
        change ((1 : D) ∈ K.val.map f ∧ Multiplicative.ofAdd z ∈ M K) ↔
          ((1 : D) ∈ J.val.map f ∧ Multiplicative.ofAdd z ∈ M J) at hh
        simpa only [Subgroup.one_mem, true_and] using hh
      exact hh'
    have hY (K : S) (y : G) (hy : y ∈ Y) : SemidirectProduct.inr y ∈ K.val :=
      K.property ⟨y, hy, rfl⟩
    apply Subtype.ext
    ext x
    rw [mem_iff_average_image_and_moving_coordinate Y ρ hi K.val (hY K),
      mem_iff_average_image_and_moving_coordinate Y ρ hi J.val (hY J), hA]
    have hm : Multiplicative.toAdd x.left - subgroup_average Y ρ (Multiplicative.toAdd x.left) ∈ U := by
      change subgroup_average Y ρ (_ - _) = 0
      rw [map_sub, subgroup_average_eq_self_of_fixed Y ρ hi _ (subgroup_average_fixed Y ρ _), sub_self]
    let z : U := ⟨_, hm⟩
    exact and_congr_right (fun _ => show z ∈ C K ↔ z ∈ C J by rw [hU])
  refine ⟨hcard, ⟨e, he⟩, fun K => ?_⟩
  have hcK := card_splitAverageImage_mul Y ρ hi K.val
    (fun y hy => K.property ⟨y, hy, rfl⟩)
  have hb : Nat.card B = Nat.card Y :=
    (Nat.card_congr (Y.equivMapOfInjective _ SemidirectProduct.inr_injective).toEquiv).symm
  have hk := Subgroup.relIndex_mul_relIndex ⊥ B K.val bot_le K.property
  simp only [Subgroup.relIndex_bot_left] at hk
  let : Finite E := Finite.of_equiv (Multiplicative V × G) SemidirectProduct.equivProd.symm
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := B))
  change Nat.card B * Nat.card ((K.val.map f).prod (M K)) = Nat.card B * B.relIndex K.val
  rw [hk, hb, Nat.card_congr ((K.val.map f).prodEquiv (M K)).toEquiv, Nat.card_prod]
  change Nat.card Y * (Nat.card (K.val.map f) * Nat.card (C K)) = Nat.card K.val
  rw [← hcK]
  ac_rfl

set_option maxHeartbeats 1300000 in
/-- At coprime prime-power projected index, a normal Sylow bottom and
disjointness from the elementary abelian kernel suffice for comparison. -/
theorem coprime_prime_power_quotient_section_comparison {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hB : B.comap S.inl = ⊥) (P : Sylow q G)
    (hn : ((B.map S.rightHom).subgroupOf (P : Subgroup G)).Normal) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let : Fintype V := Fintype.ofFinite V
  have hV : Nat.card (Multiplicative V) = p ^ Module.finrank (ZMod p) V := by
    change Nat.card V = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hcp : q.Coprime (Nat.card (Multiplicative V)) := hV.symm ▸ hc.symm.pow_right _
  obtain ⟨s, hindex, hcoord, e, he⟩ := sylow_restricted_split_interval S B hi hcp P
  let T := (P : Subgroup G).comap S.rightHom
  let C := (B.subgroupOf T).map s.semidirectProductMulEquiv.symm.toMonoidHom
  let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
  let : Y.Normal := hn
  let : Fintype Y := Fintype.ofFinite Y
  have hY := pgroup_subgroup_card_cast_ne_zero P.isPGroup' hc Y
  let ρ := linearizePrimeModuleAction p s.conjAct
  let D := Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)
  let c : (Multiplicative V ⋊[s.conjAct] (P : Subgroup G)) ≃* D :=
    SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) (fun g => by
      rw [show linearActionMulAut ρ = s.conjAct from linearActionMulAut_linearizePrimeModuleAction p _]
      ext x
      rfl)
  let B' := Y.map (SemidirectProduct.inr : (P : Subgroup G) →* D)
  have hC : C.map c.toMonoidHom = B' := by
    ext x
    have hm : x ∈ C.map c.toMonoidHom ↔ x.left = 1 ∧ x.right ∈ Y := by
      rw [Subgroup.map_equiv_eq_comap_symm' c C]
      have h := hcoord (c.symm x)
      rw [hB, Subgroup.mem_bot] at h
      exact h
    rw [hm]
    constructor
    · rintro ⟨hl, hr⟩
      exact ⟨x.right, hr, SemidirectProduct.ext hl.symm rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨rfl, hy⟩
  let A := linear_fixed_submodule Y ρ
  let U := (subgroup_average Y ρ).ker
  let D' := (Multiplicative A ⋊[linearActionMulAut (quotientFixedAction Y ρ)] ((P : Subgroup G) ⧸ Y)) ×
    Multiplicative U
  obtain ⟨hcard, f, hf⟩ := normal_section_interval_embedding Y ρ hY
  let e' : {K : Subgroup E // B ≤ K} ↪ {K : Subgroup D // B' ≤ K} :=
    { toFun := fun K => ⟨(e K).val.map c.toMonoidHom, hC ▸ Subgroup.map_mono (e K).property⟩
      inj' := by
        intro K K' hh
        exact e.injective (Subtype.ext (Subgroup.map_injective c.injective (congrArg Subtype.val hh))) }
  have hc' : Nat.card D' = B.index := by
    calc
      _ = B'.index := hcard
      _ = (C.map c.toMonoidHom).index := congrArg Subgroup.index hC.symm
      _ = B.index := (Subgroup.index_map_equiv C c).trans hindex
  refine ⟨D', inferInstance, hc', e'.trans f, fun K => ?_⟩
  calc
    Nat.card (f (e' K)) = B'.relIndex (e' K).val := hf (e' K)
    _ = (C.map c.toMonoidHom).relIndex ((e K).val.map c.toMonoidHom) :=
      congrArg (fun J : Subgroup D => J.relIndex (e' K).val) hC.symm
    _ = B.relIndex K.val :=
      (Subgroup.relIndex_map_map_of_injective C (e K).val c.injective).trans (he K)

/-- The extension map induced by quotienting an invariant submodule. -/
noncomputable def splitModuleQuotientHom {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (ρ : G →* V ≃ₗ[F] V)
    (L : Submodule F V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) :
    (Multiplicative V ⋊[linearActionMulAut ρ] G) →*
      (Multiplicative (V ⧸ L) ⋊[linearActionMulAut (quotientModuleAction ρ L hL)] G) :=
  SemidirectProduct.map L.mkQ.toAddMonoidHom.toMultiplicative (MonoidHom.id G)
    (fun g => MonoidHom.ext fun x => congrArg Multiplicative.ofAdd
      (quotientModuleAction_mkQ ρ L hL g (Multiplicative.toAdd x)).symm)

set_option maxHeartbeats 900000 in
/-- Factoring an ambient-invariant bottom intersection preserves the
interval and reduces it to the section case. -/
theorem normal_split_bottom_interval_embedding {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) [Y.Normal] [Fintype Y] (ρ : G →* V ≃ₗ[ZMod p] V)
    (hi : (Fintype.card Y : ZMod p) ≠ 0) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) :
    let τ := quotientModuleAction ρ L hL
    let A := linear_fixed_submodule Y τ
    let U := (subgroup_average Y τ).ker
    let E' := (Multiplicative A ⋊[linearActionMulAut (quotientFixedAction Y τ)] (G ⧸ Y)) × Multiplicative U
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card E' = B.index ∧
      ∃ e : {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) // B ≤ K} ↪ Subgroup E',
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let τ := quotientModuleAction ρ L hL
  let D := Multiplicative (V ⧸ L) ⋊[linearActionMulAut τ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let B' := Y.map (SemidirectProduct.inr : G →* D)
  let f := splitModuleQuotientHom ρ L hL
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨v, hv⟩ := L.mkQ_surjective (Multiplicative.toAdd x.left)
    exact ⟨⟨Multiplicative.ofAdd v, x.right⟩, SemidirectProduct.ext (congrArg Multiplicative.ofAdd hv) rfl⟩
  have hker : f.ker ≤ B := by
    intro x hx
    have hl := congrArg (fun z : D => Multiplicative.toAdd z.left) hx
    change L.mkQ (Multiplicative.toAdd x.left) = 0 at hl
    have hr : x.right = 1 := congrArg (fun z : D => z.right) hx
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
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  obtain ⟨hcard, e, he⟩ := normal_section_interval_embedding Y τ hi
  let e' : {K : Subgroup E // B ≤ K} ↪ {K : Subgroup D // B' ≤ K} :=
    { toFun := fun K => ⟨K.val.map f, hB ▸ Subgroup.map_mono K.property⟩
      inj' := by
        intro K J h
        have hh : K.val.map f = J.val.map f := congrArg Subtype.val h
        have hh' := congrArg (Subgroup.comap f) hh
        rw [Subgroup.comap_map_eq_self (hker.trans K.property),
          Subgroup.comap_map_eq_self (hker.trans J.property)] at hh'
        exact Subtype.ext hh' }
  refine ⟨hcard.trans ((congrArg Subgroup.index hB.symm).trans
    (Subgroup.index_map_eq _ hf hker)), e'.trans e, fun K => ?_⟩
  calc
    Nat.card (e (e' K)) = B'.relIndex (e' K).val := he (e' K)
    _ = (B.map f).relIndex (K.val.map f) :=
      congrArg (fun T : Subgroup D => T.relIndex (e' K).val) hB.symm
    _ = B.relIndex K.val := by
      rw [Subgroup.relIndex_map_map, sup_of_le_left hker, sup_of_le_left (hker.trans K.property)]

/-- A lift whose kernel coordinate is in the subgroup gives the pure section. -/
theorem section_mem_of_left_mem {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (ρ : G →* V ≃ₗ[F] V)
    (K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G))
    (x : Multiplicative V ⋊[linearActionMulAut ρ] G) (hx : x ∈ K)
    (hl : SemidirectProduct.inl x.left ∈ K) : SemidirectProduct.inr x.right ∈ K := by
  have he : (SemidirectProduct.inl x.left)⁻¹ * x = SemidirectProduct.inr x.right :=
    calc
      _ = (SemidirectProduct.inl x.left)⁻¹ *
          (SemidirectProduct.inl x.left * SemidirectProduct.inr x.right) :=
        congrArg _ (SemidirectProduct.inl_left_mul_inr_right x).symm
      _ = _ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  exact he ▸ K.mul_mem (K.inv_mem hl) hx

/-- If the normal bottom has zero fixed space, every overgroup contains
the section throughout its own projection. -/
theorem section_mem_of_average_eq_zero {G V : Type*} [Group G] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (Y : Subgroup G) [Y.Normal] [Fintype Y]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hi : (Fintype.card Y : ZMod p) ≠ 0)
    (hz : subgroup_average Y ρ = 0)
    (K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G))
    (hY : ∀ y ∈ Y, SemidirectProduct.inr y ∈ K) :
    ∀ g ∈ K.map SemidirectProduct.rightHom, SemidirectProduct.inr g ∈ K := by
  rintro g ⟨x, hx, rfl⟩
  have hl := moving_coordinate_mem_splitKernelIntersection Y ρ hi K hY x hx
  rw [hz, LinearMap.zero_apply, sub_zero, mem_splitKernelIntersection] at hl
  exact section_mem_of_left_mem ρ K x hx hl

set_option maxHeartbeats 1300000 in
/-- If every overgroup contains the section on its projection, a
rank-preserving comparison for the projected interval lifts to a
direct-product comparison. -/
theorem split_interval_embedding_of_sections {G V Q : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    [Group Q] [Finite Q]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hQ : Nat.card Q = Y.index)
    (eJ : {J : Subgroup G // Y ≤ J} ↪ Subgroup Q)
    (heJ : ∀ J, Nat.card (eJ J) = Y.relIndex J.val)
    (hsec : ∀ K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G),
      splitCoordinateSubgroup Y ρ L hL ≤ K →
      ∀ g ∈ K.map SemidirectProduct.rightHom, SemidirectProduct.inr g ∈ K) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let E' := Multiplicative (V ⧸ L) × Q
    Nat.card E' = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup E',
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let E' := Multiplicative (V ⧸ L) × Q
  let π : E →* G := SemidirectProduct.rightHom
  let S := {K : Subgroup E // B ≤ K}
  let D (K : S) := splitKernelIntersection ρ K.val
  let J (K : S) := K.val.map π
  have hD (K : S) : L ≤ D K := fun _ h => K.property ⟨h, Y.one_mem⟩
  have hJ (K : S) : Y ≤ J K := by
    have h := Subgroup.map_mono (f := π) K.property
    rw [splitCoordinateSubgroup_map_right] at h
    exact h
  have hK (K : S) : ∀ g ∈ J K, SemidirectProduct.inr g ∈ K.val :=
    hsec K.val K.property
  let j (K : S) := eJ ⟨J K, hJ K⟩
  have hjr (K : S) : Nat.card (j K) = Y.relIndex (J K) := heJ ⟨J K, hJ K⟩
  let M (K : S) : Subgroup (Multiplicative (V ⧸ L)) := ((D K).map L.mkQ).toAddSubgroup.toSubgroup
  let e (K : S) : Subgroup E' := (M K).prod (j K)
  have he : Function.Injective e := by
    intro K T h
    have hm : (D K).map L.mkQ = (D T).map L.mkQ := by
      ext z
      have hh := SetLike.ext_iff.mp h (Multiplicative.ofAdd z, (1 : Q))
      change (z ∈ (D K).map L.mkQ ∧ (1 : Q) ∈ j K) ↔
        (z ∈ (D T).map L.mkQ ∧ (1 : Q) ∈ j T) at hh
      simpa only [Subgroup.one_mem, and_true] using hh
    have hj : j K = j T := by
      ext z
      have hh := SetLike.ext_iff.mp h ((1 : Multiplicative (V ⧸ L)), z)
      change ((1 : Multiplicative (V ⧸ L)) ∈ M K ∧ z ∈ j K) ↔
        ((1 : Multiplicative (V ⧸ L)) ∈ M T ∧ z ∈ j T) at hh
      simpa only [Subgroup.one_mem, true_and] using hh
    have hDe : D K = D T := congrArg Subtype.val
      (quotient_intersection_injective L (a₁ := ⟨D K, hD K⟩) (a₂ := ⟨D T, hD T⟩) hm)
    have hJe : J K = J T := congrArg Subtype.val (eJ.injective hj)
    have hk := eq_splitCoordinateSubgroup_of_projection_eq (J K) ρ K.val rfl (hK K)
    have ht := eq_splitCoordinateSubgroup_of_projection_eq (J T) ρ T.val rfl (hK T)
    apply Subtype.ext
    rw [hk, ht]
    exact SetLike.ext fun x => by
      change Multiplicative.toAdd x.left ∈ D K ∧ x.right ∈ J K ↔
        Multiplicative.toAdd x.left ∈ D T ∧ x.right ∈ J T
      rw [hDe, hJe]
  have hr (K : S) : Nat.card (e K) = B.relIndex K.val := by
    change Nat.card ((M K).prod (j K)) = _
    rw [Nat.card_congr ((M K).prodEquiv (j K)).toEquiv, Nat.card_prod,
      splitSubgroup_relIndex ρ _ _ K.property,
      splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right]
    change Nat.card ((D K).map L.mkQ) * Nat.card (j K) =
      p ^ (Module.finrank F (D K) - Module.finrank F L) * Y.relIndex (J K)
    rw [hjr K]
    congr 1
    let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
    let : Fintype ((D K).map L.mkQ) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    congr 1
    have hd := finrank_map_mkQ_add L (D K) (hD K)
    change Module.finrank F ((D K).map L.mkQ) + Module.finrank F L = Module.finrank F (D K) at hd
    dsimp [F] at hd ⊢
    omega
  refine ⟨?_, ⟨e, he⟩, hr⟩
  let K : S := ⟨⊤, le_top⟩
  have ht : e K = ⊤ := by
    have htop : D K = ⊤ := by ext v; simp [D, K, mem_splitKernelIntersection]
    have hm : M K = ⊤ := by
      apply top_unique
      intro v _
      change Multiplicative.toAdd v ∈ (D K).map L.mkQ
      obtain ⟨w, hw⟩ := L.mkQ_surjective (Multiplicative.toAdd v)
      exact Submodule.mem_map.mpr ⟨w, htop.symm ▸ Submodule.mem_top, hw⟩
    have hj : J K = ⊤ := Subgroup.map_top_of_surjective π SemidirectProduct.rightHom_surjective
    have hjt : j K = ⊤ := by
      apply Subgroup.eq_of_le_of_card_ge le_top
      rw [hjr K, hj, Subgroup.relIndex_top_right, Subgroup.card_top, hQ]
    change (M K).prod (j K) = ⊤
    rw [hm, hjt, Subgroup.top_prod_top]
  have hh := hr K
  rw [ht, Subgroup.card_top] at hh
  exact hh.trans (Subgroup.relIndex_top_right B)

/-- With zero bottom-fixed space, the entire interval compares to the
direct product of the two relative coordinate spaces. The bottom
intersection only has to be invariant under the bottom projection. -/
theorem normal_bottom_zero_average_interval_embedding {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) [Y.Normal] [Fintype Y] (ρ : G →* V ≃ₗ[ZMod p] V)
    (hi : (Fintype.card Y : ZMod p) ≠ 0) (hz : subgroup_average Y ρ = 0)
    (L : Submodule (ZMod p) V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let E' := Multiplicative (V ⧸ L) × (G ⧸ Y)
    Nat.card E' = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup E',
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let q := QuotientGroup.mk' Y
  let e : {J : Subgroup G // Y ≤ J} ↪ Subgroup (G ⧸ Y) :=
    { toFun := fun J => J.val.map q
      inj' := by
        intro J K h
        have hJ : q.ker ≤ J.val := (QuotientGroup.ker_mk' Y).symm ▸ J.property
        have hK : q.ker ≤ K.val := (QuotientGroup.ker_mk' Y).symm ▸ K.property
        have hh := congrArg (Subgroup.comap q) h
        rw [Subgroup.comap_map_eq_self hJ, Subgroup.comap_map_eq_self hK] at hh
        exact Subtype.ext hh }
  have he (J : {J : Subgroup G // Y ≤ J}) : Nat.card (e J) = Y.relIndex J.val := by
    change Nat.card (J.val.map q) = _
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  exact split_interval_embedding_of_sections Y ρ L hL Y.index_eq_card.symm e he
    (fun K hK => section_mem_of_average_eq_zero Y ρ hi hz K
      (fun _ hy => hK ⟨L.zero_mem, hy⟩))

/-- A nontrivial normal bottom action on an irreducible module has zero
averaging projection. -/
theorem subgroup_average_eq_zero_of_irreducible {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Y.Normal] [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hi : (Fintype.card Y : F) ≠ 0)
    (hirr : ∀ D : Submodule F V, (∀ g, ∀ v ∈ D, ρ g v ∈ D) → D = ⊥ ∨ D = ⊤)
    (ha : ∃ y ∈ Y, ∃ v, ρ y v ≠ v) : subgroup_average Y ρ = 0 := by
  let A := linear_fixed_submodule Y ρ
  have hn : A ≠ ⊤ := by
    obtain ⟨y, hy, v, hv⟩ := ha
    intro he
    have hm : v ∈ A := he.symm ▸ Submodule.mem_top
    exact hv (hm y hy)
  have hc : A = ⊥ := (hirr A (fun g v hv => (linearFixedAction Y ρ g ⟨v, hv⟩).property)).resolve_right hn
  apply LinearMap.range_eq_bot.mp
  rw [subgroup_average_range Y ρ hi]
  exact hc

set_option maxHeartbeats 1400000 in
/-- Write the Sylow-restricted interval in terms of the canonical linear
action. The two bottom coordinates are determined by the original extension. -/
theorem sylow_restricted_linear_interval {G E V : Type*}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q) (P : Sylow q G) :
    let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
    let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
    let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
    let D := Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)
    ∃ (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L),
      let C := splitCoordinateSubgroup Y ρ L hL
      C.index = B.index ∧
        ∃ e : {K : Subgroup E // B ≤ K} ↪ {J : Subgroup D // C ≤ J},
          ∀ K, C.relIndex (e K).val = B.relIndex K.val := by
  let : Fintype V := Fintype.ofFinite V
  have hV : Nat.card (Multiplicative V) = p ^ Module.finrank (ZMod p) V := by
    change Nat.card V = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hcp : q.Coprime (Nat.card (Multiplicative V)) := hV.symm ▸ hc.symm.pow_right _
  obtain ⟨s, hindex, hcoord, e, he⟩ := sylow_restricted_split_interval S B hi hcp P
  let T := (P : Subgroup G).comap S.rightHom
  let C := (B.subgroupOf T).map s.semidirectProductMulEquiv.symm.toMonoidHom
  let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  let D := Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)
  have hact : s.conjAct = (quotientConjAction S).comp (P : Subgroup G).subtype :=
    restrictExtension_splitting_conjAct S P s
  let c : (Multiplicative V ⋊[s.conjAct] (P : Subgroup G)) ≃* D :=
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

set_option maxHeartbeats 1300000 in
/-- Composite coprime prime-power projected index is covered when the
normal Sylow bottom has an invariant intersection, or when it acts
nontrivially on an irreducible Sylow coefficient module. -/
theorem coprime_prime_power_quotient_bottom_comparison {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q) (P : Sylow q G)
    (hn : ((B.map S.rightHom).subgroupOf (P : Subgroup G)).Normal)
    (hcase :
      let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      (∀ g, ∀ v ∈ L, ρ g v ∈ L) ∨
        ((∀ W : Submodule (ZMod p) V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
          ∃ y ∈ Y, ∃ v, ρ y v ≠ v)) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  let G' := Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)
  let : Y.Normal := hn
  let : Fintype Y := Fintype.ofFinite Y
  have hY := pgroup_subgroup_card_cast_ne_zero P.isPGroup' hc Y
  obtain ⟨hL, hidx, e, he⟩ := sylow_restricted_linear_interval S B hi hc P
  let C := splitCoordinateSubgroup Y ρ L hL
  have hmodel : ∃ (D : Type u) (_ : Group D), Nat.card D = C.index ∧
      ∃ f : {K : Subgroup G' // C ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (f K) = C.relIndex K.val := by
    rcases hcase with h | ⟨hirr, ha⟩
    · let τ := quotientModuleAction ρ L h
      let A := linear_fixed_submodule Y τ
      let U := (subgroup_average Y τ).ker
      obtain ⟨hd, f, hf⟩ := normal_split_bottom_interval_embedding Y ρ hY L h
      exact ⟨(Multiplicative A ⋊[linearActionMulAut (quotientFixedAction Y τ)] ((P : Subgroup G) ⧸ Y)) ×
        Multiplicative U, inferInstance, hd, f, hf⟩
    · have hz := subgroup_average_eq_zero_of_irreducible Y ρ hY hirr ha
      obtain ⟨hd, f, hf⟩ := normal_bottom_zero_average_interval_embedding Y ρ hY hz L hL
      exact ⟨Multiplicative (V ⧸ L) × ((P : Subgroup G) ⧸ Y), inferInstance, hd, f, hf⟩
  obtain ⟨D, _, hd, f, hf⟩ := hmodel
  exact ⟨D, inferInstance, hd.trans hidx, e.trans f, fun K => (hf (e K)).trans (he K)⟩

/-- If the bottom intersection generates the full coefficient space
under each covering projection, the prime-power projection
comparison lifts without a normality hypothesis on the bottom. -/
theorem split_prime_power_projected_comparison_of_spanning_bottom {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p q a : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hi : Y.index = q ^ a)
    (hspan : ∀ J : Subgroup G, Y ⋖ J → ∀ D : Submodule (ZMod p) V, L ≤ D →
      (∀ j ∈ J, ∀ v ∈ D, ρ j v ∈ D) → D = ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let Q := Multiplicative (Fin a → ZMod q)
  have hc : Nat.card Q = Y.index := by
    change Nat.card (Fin a → ZMod q) = Y.index
    rw [hi, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card]
  obtain ⟨e, he⟩ := prime_power_interval_rank_embedding Y hi
  refine split_interval_embedding_of_sections Y ρ L hL hc e he (fun K hK => ?_)
  let J := K.map SemidirectProduct.rightHom
  have hYJ : Y ≤ J := by
    have h := Subgroup.map_mono (f := SemidirectProduct.rightHom) hK
    rw [splitCoordinateSubgroup_map_right] at h
    exact h
  by_cases hh : J = Y
  · intro j hj
    exact hK ⟨L.zero_mem, hh ▸ hj⟩
  · let D := splitKernelIntersection ρ K
    obtain ⟨T, hYT, hTJ⟩ := exists_covBy_le_of_lt (lt_of_le_of_ne hYJ (Ne.symm hh))
    have hd : D = ⊤ := hspan T hYT D
      (fun _ hv => hK ⟨hv, Y.one_mem⟩)
      (fun j hj => splitKernelIntersection_invariant ρ K j (hTJ hj))
    rintro g ⟨x, hx, rfl⟩
    have hl : Multiplicative.toAdd x.left ∈ D := hd.symm ▸ Submodule.mem_top
    exact section_mem_of_left_mem ρ K x hx hl

/-- The spanning criterion on covers of the Sylow bottom gives a
comparison for the original coprime elementary abelian extension. -/
theorem coprime_prime_power_quotient_comparison_of_spanning_bottom {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q) (P : Sylow q G)
    (hspan :
      let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      ∀ J : Subgroup (P : Subgroup G), Y ⋖ J → ∀ D : Submodule (ZMod p) V, L ≤ D →
        (∀ j ∈ J, ∀ v ∈ D, ρ j v ∈ D) → D = ⊤) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  obtain ⟨hL, hidx, e, he⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨hcard, f, hf⟩ := split_prime_power_projected_comparison_of_spanning_bottom Y ρ L hL hy hspan
  exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance,
    hcard.trans hidx, e.trans f, fun K => (hf (e K)).trans (he K)⟩

set_option maxHeartbeats 1300000 in
/-- For any projected subgroup and invariant kernel intersection, the
fiber is parametrized by relative cocycles for the restricted action. -/
noncomputable def split_projection_fiber_equiv_relative_cocycles {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V]
    (Y J : Subgroup G) (hYJ : Y ≤ J) (ρ : G →* V ≃ₗ[F] V)
    (D : Submodule F V) (hD : ∀ j ∈ J, ∀ v ∈ D, ρ j v ∈ D) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let τ := quotientModuleAction (ρ.comp J.subtype) D (fun j => hD j.val j.property)
    {K : Subgroup E //
      K.map SemidirectProduct.rightHom = J ∧
        (∀ y ∈ Y, SemidirectProduct.inr y ∈ K) ∧
        (∀ v : V, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K ↔ v ∈ D)} ≃
      {c : J → V ⧸ D // (∀ x y, c (x * y) = c x + τ x (c y)) ∧
        ∀ y ∈ Y.subgroupOf J, c y = 0} := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let S := {K : Subgroup E // K.map SemidirectProduct.rightHom = J ∧
    ∀ y ∈ Y, SemidirectProduct.inr y ∈ K}
  let E' := Multiplicative V ⋊[linearActionMulAut (ρ.comp J.subtype)] J
  let T := {K : Subgroup E' // Function.Surjective (SemidirectProduct.rightHom ∘ K.subtype) ∧
    ∀ y ∈ Y.subgroupOf J, SemidirectProduct.inr y ∈ K}
  let H (K : Subgroup E) := ∀ v : V, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K ↔ v ∈ D
  let H' (K : Subgroup E') := ∀ v : V, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K ↔ v ∈ D
  let a : {K : Subgroup E // K.map SemidirectProduct.rightHom = J ∧
      (∀ y ∈ Y, SemidirectProduct.inr y ∈ K) ∧ H K} ≃ {K : S // H K.val} :=
    { toFun := fun K => ⟨⟨K.val, K.property.1, K.property.2.1⟩, K.property.2.2⟩
      invFun := fun K => ⟨K.val.val, K.val.property.1, K.val.property.2, K.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b : S ≃ T := splitFiberEquivFullProjection Y J hYJ ρ
  have hb (K : S) : H K.val ↔ H' (b K).val := Iff.rfl
  let c : {K : T // H' K.val} ≃ {K : Subgroup E' //
      Function.Surjective (SemidirectProduct.rightHom ∘ K.subtype) ∧
        (∀ y ∈ Y.subgroupOf J, SemidirectProduct.inr y ∈ K) ∧ H' K} :=
    { toFun := fun K => ⟨K.val.val, K.val.property.1, K.val.property.2, K.property⟩
      invFun := fun K => ⟨⟨K.val, K.property.1, K.property.2.1⟩, K.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (a.trans (b.subtypeEquiv hb)).trans
    (c.trans (split_fiber_equiv_relative_cocycles (Y.subgroupOf J) (ρ.comp J.subtype) D
      (fun j => hD j.val j.property)))

/-- The order of a fiber at invertible relative index is the order of the
bottom-fixed quotient modulo the projection-fixed subspace. -/
theorem card_split_projection_fiber {G F V : Type*}
    [Group G] [Finite G] [Field F] [AddCommGroup V] [Module F V]
    (Y J : Subgroup G) (hYJ : Y ≤ J) (ρ : G →* V ≃ₗ[F] V)
    (D : Submodule F V) (hD : ∀ j ∈ J, ∀ v ∈ D, ρ j v ∈ D)
    (hi : (Y.relIndex J : F) ≠ 0) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let τ := quotientModuleAction (ρ.comp J.subtype) D (fun j => hD j.val j.property)
    let A := linear_fixed_submodule (Y.subgroupOf J) τ
    let U := (linear_fixed_submodule ⊤ τ).comap A.subtype
    Nat.card {K : Subgroup E //
      K.map SemidirectProduct.rightHom = J ∧
        (∀ y ∈ Y, SemidirectProduct.inr y ∈ K) ∧
        (∀ v : V, SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ K ↔ v ∈ D)} =
      Nat.card (A ⧸ U) :=
  (Nat.card_congr (split_projection_fiber_equiv_relative_cocycles Y J hYJ ρ D hD)).trans
    (relative_cocycle_card_eq_fixed_quotient (Y.subgroupOf J) _ hi)

end LeftToSolve.MO242299
