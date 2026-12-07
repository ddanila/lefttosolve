import MixedCoprimeComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

set_option maxHeartbeats 1500000 in
/-- The projection fiber is the sum of its kernel-coordinate multiplicities when the relative indices are invertible. -/
theorem split_projection_fiber_card_eq_coordinate_sum_of_indices {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : ∀ J : Subgroup G, Y ≤ J → (Y.relIndex J : ZMod p) ≠ 0) (J : Subgroup G)
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}] :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} =
      ∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}, splitCoordinateMultiplicity Y ρ L z.val := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let C := SplitIntervalCoordinates Y ρ L
  let f := splitIntervalCoordinates Y ρ L hL
  let S := {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J}
  let T := {z : C // z.val.1 = J}
  let g (K : S) : T := ⟨f K.val, K.property⟩
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hm (z : T) : Nat.card {K // g K = z} = splitCoordinateMultiplicity Y ρ L z.val := by
    let e : {K // g K = z} ≃ {K // f K = z.val} :=
      { toFun := fun K => ⟨K.val.val, congrArg Subtype.val K.property⟩
        invFun := fun K => ⟨⟨K.val, by
          exact (congrArg (fun z : C => z.val.1) K.property).trans z.property⟩,
          Subtype.ext K.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    exact card_splitIntervalCoordinates_fiber Y ρ L hL z.val
      (hi _ z.val.property.1)
  change Nat.card S = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
  exact Finset.sum_congr rfl fun z _ => hm z

set_option maxHeartbeats 1500000 in
/-- Separate each invariant kernel coordinate into the fixed space and the kernel of bottom averaging. -/
theorem weighted_bottom_fixed_coordinates
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) [Fintype Y] (hr : (Fintype.card Y : ZMod p) ≠ 0)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (J : Subgroup G) :
    let F := ZMod p
    let β := quotientModuleAction ρ L hL
    let A := linear_fixed_submodule Y β
    let W := (subgroup_average Y β).ker
    let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
    ∃ f : T → Submodule F W × Submodule F A, Function.Injective f ∧
      ∀ z, f z = ((z.val.val.2.map L.mkQ).comap W.subtype,
        (z.val.val.2.map L.mkQ).comap A.subtype) ∧
        splitCoordinateMultiplicity Y ρ L z.val ≤
          p ^ (Module.finrank F A - Module.finrank F (f z).2) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let W := (subgroup_average Y β).ker
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let X (z : T) : Submodule F Q := z.val.val.2.map L.mkQ
  have hX (z : T) : ∀ g ∈ Y, ∀ v ∈ X z, β g v ∈ X z := by
    intro g hg v hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_map.mpr ⟨ρ g u, z.val.property.2.2 g (z.val.property.1 hg) u hu, rfl⟩
  let f (z : T) : Submodule F W × Submodule F A := ((X z).comap W.subtype, (X z).comap A.subtype)
  have hs (z : T) : X z = (X z ⊓ A) ⊔ (X z ⊓ W) := by
    have hh := (invariant_submodule_eq_fixed_sup_moving Y β hr (X z) (hX z)).1
    rwa [subgroup_average_range Y β hr] at hh
  have hf : Function.Injective f := by
    intro x y he
    have h₁ := congrArg (fun z : Submodule F W × Submodule F A => z.1.map W.subtype) he
    change ((X x).comap W.subtype).map W.subtype = ((X y).comap W.subtype).map W.subtype at h₁
    rw [Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype] at h₁
    have h₂ := congrArg (fun z : Submodule F W × Submodule F A => z.2.map A.subtype) he
    change ((X x).comap A.subtype).map A.subtype = ((X y).comap A.subtype).map A.subtype at h₂
    rw [Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype] at h₂
    have hfix' : X x ⊓ A = X y ⊓ A := by simpa only [inf_comm] using h₂
    have hmove : X x ⊓ W = X y ⊓ W := by simpa only [inf_comm] using h₁
    have hxy := (hs x).trans ((congrArg₂ (· ⊔ ·) hfix' hmove).trans (hs y).symm)
    have hh := L.comapMkQRelIso.symm.injective
      (a₁ := ⟨x.val.val.2, x.val.property.2.1⟩)
      (a₂ := ⟨y.val.val.2, y.val.property.2.1⟩) hxy
    exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm) (congrArg Subtype.val hh)))
  let weight (U : Submodule F A) := p ^ (Module.finrank F A - Module.finrank F U)
  have hweight (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ weight (f z).2 := by
    let J' := z.val.val.1
    let D := z.val.val.2
    let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
    let τ := quotientModuleAction (ρ.comp J'.subtype) D
      (fun j => z.val.property.2.2 j.val j.property)
    let A' := linear_fixed_submodule (Y.subgroupOf J') τ
    let B' := linear_fixed_submodule ⊤ τ
    let t := L.mapQ D LinearMap.id z.val.property.2.1
    have he (j : J') (u : Q) : t (β j.val u) = τ j (t u) := by
      obtain ⟨w, rfl⟩ := L.mkQ_surjective u
      rfl
    let g : A →ₗ[F] A' := (t.comp A.subtype).codRestrict A' fun v j hj => by
      change τ j (t v.val) = t v.val
      rw [← he, v.property j.val hj]
    have hg : Function.Surjective g := by
      intro x
      obtain ⟨v, hv⟩ := D.mkQ_surjective x.val
      have ht : t (L.mkQ v) = x.val := hv
      have hh (y : Y) : β y.val (L.mkQ v) - L.mkQ v ∈ t.ker := by
        change t _ = 0
        rw [map_sub, he ⟨y.val, z.val.property.1 y.property⟩, ht, x.property _ y.property, sub_self]
      obtain ⟨w, hw, hwv⟩ := exists_fixed_representative_of_fixed_quotient Y β hr t.ker (L.mkQ v) hh
      refine ⟨⟨w, fun y hy => hw ⟨y, hy⟩⟩, Subtype.ext ?_⟩
      change t w = x.val
      change t (w - L.mkQ v) = 0 at hwv
      rw [map_sub, ht] at hwv
      exact sub_eq_zero.mp hwv
    change Nat.card (A' ⧸ B'.comap A'.subtype) ≤ weight (f z).2
    apply (Nat.card_le_card_of_surjective _ (B'.comap A'.subtype).mkQ_surjective).trans
    have htker : t.ker = X z := by
      change (L.mapQ D LinearMap.id z.val.property.2.1).ker = D.map L.mkQ
      rw [Submodule.ker_mapQ, Submodule.comap_id]
    have hk : g.ker = (f z).2 := by
      ext v
      change g v = 0 ↔ v.val ∈ X z
      rw [← htker]
      change g v = 0 ↔ t v.val = 0
      exact ⟨congrArg Subtype.val, fun hv => Subtype.ext hv⟩
    rw [← Nat.card_congr (g.quotKerEquivOfSurjective hg).toEquiv, hk]
    let : Finite (A ⧸ (f z).2) := Finite.of_surjective (f z).2.mkQ (f z).2.mkQ_surjective
    let : Fintype (A ⧸ (f z).2) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    have hd := (f z).2.finrank_quotient_add_finrank
    change Module.finrank F (A ⧸ (f z).2) + Module.finrank F (f z).2 = Module.finrank F A at hd
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
  exact ⟨f, hf, fun z => ⟨rfl, hweight z⟩⟩

set_option maxHeartbeats 1500000 in
/-- Bound a projection fiber by a weighted sum over fixed-space coordinates and a count of moving coordinates. -/
theorem mixed_projection_fiber_le_of_bottom_fixed_codimension_weights
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) [Fintype Y] (hr : (Fintype.card Y : ZMod p) ≠ 0)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : ∀ J : Subgroup G, Y ≤ J → (Y.relIndex J : ZMod p) ≠ 0) (J : Subgroup G) :
    let F := ZMod p
    let Q := V ⧸ L
    let β := quotientModuleAction ρ L hL
    let A := linear_fixed_submodule Y β
    let W := (subgroup_average Y β).ker
    let _ : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
    let _ : Fintype (Submodule F A) := Fintype.ofFinite _
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule F W) * ∑ U : Submodule F A, p ^ (Module.finrank F A - Module.finrank F U) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let W := (subgroup_average Y β).ker
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype (Submodule F A) := Fintype.ofFinite _
  let : Fintype (Submodule F W) := Fintype.ofFinite _
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Fintype T := Fintype.ofFinite _
  obtain ⟨f, hf, hweight⟩ := weighted_bottom_fixed_coordinates Y hr ρ L hL J
  let weight (U : Submodule F A) := p ^ (Module.finrank F A - Module.finrank F U)
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L (fun g _ => hL g) hi J]
  calc
    _ ≤ ∑ z : T, weight (f z).2 := Finset.sum_le_sum (fun z _ => (hweight z).2)
    _ = ∑ z ∈ Finset.univ.image f, weight z.2 := by rw [Finset.sum_image hf.injOn]
    _ ≤ ∑ z : Submodule F W × Submodule F A, weight z.2 := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = Nat.card (Submodule F W) * ∑ U : Submodule F A, weight U := by
      rw [Fintype.sum_prod_type]
      simp [Nat.card_eq_fintype_card]

set_option maxHeartbeats 1500000 in
/-- Combine a projected interval comparison with the coefficient-subspace count in a direct product. -/
theorem split_total_comparison_of_projected_count_bound {G V T : Type*} [Group T] [Finite T]
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = Nat.card T)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T))
    (hs : let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      Nat.card {K : Subgroup E // B ≤ K} ≤
        Nat.card {J : Subgroup G // Y ≤ J} * Nat.card (Submodule (ZMod p) (V ⧸ L))) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let Q := V ⧸ L
  let D := Multiplicative Q × T
  let I := {J : Subgroup G // Y ≤ J}
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  refine ⟨?_, ?_⟩
  · have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
      ext x
      simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
    change Nat.card D = B.index
    rw [Nat.card_prod]
    change Nat.card Q * Nat.card T = B.index
    rw [hQ, ← Subgroup.relIndex_top_right,
      splitSubgroup_relIndex ρ B ⊤ le_top, splitCoordinateSubgroup_kernelIntersection,
      splitCoordinateSubgroup_map_right,
      Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
      Subgroup.relIndex_top_right, hi, htop, finrank_top]
  · let : Fintype I := Fintype.ofFinite _
    let : Fintype (Subgroup T) := Fintype.ofFinite _
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card I ≤ Fintype.card (Subgroup T) by
        simpa only [← Nat.card_eq_fintype_card] using he)
    let c : Submodule F Q ≃ Subgroup (Multiplicative Q) :=
      (AddSubgroup.toZModSubmodule p).symm.toEquiv.trans AddSubgroup.toSubgroup.toEquiv
    let g (x : I × Submodule F Q) : Subgroup D := (c x.2).prod (e x.1)
    have hg : Function.Injective g := by
      intro x y he
      have h₁ : e x.1 = e y.1 := by
        ext t
        have hxy : ((1 : Multiplicative Q), t) ∈ g x ↔ ((1 : Multiplicative Q), t) ∈ g y := by rw [he]
        change (1 ∈ c x.2 ∧ t ∈ e x.1) ↔ (1 ∈ c y.2 ∧ t ∈ e y.1) at hxy
        simpa only [Subgroup.one_mem, true_and] using hxy
      have h₂ : c x.2 = c y.2 := by
        ext q
        have hxy : (q, (1 : T)) ∈ g x ↔ (q, (1 : T)) ∈ g y := by rw [he]
        change (q ∈ c x.2 ∧ 1 ∈ e x.1) ↔ (q ∈ c y.2 ∧ 1 ∈ e y.1) at hxy
        simpa only [Subgroup.one_mem, and_true] using hxy
      exact Prod.ext (e.injective h₁) (c.injective h₂)
    exact hs.trans ((Nat.card_prod I (Submodule F Q)).symm.trans_le (Nat.card_le_card_of_injective g hg))

set_option maxHeartbeats 1500000 in
/-- A uniform coefficient-subspace bound on projection fibers lifts a projected interval comparison. -/
theorem split_total_comparison_of_uniform_projection_bounds {G V T : Type*} [Group T] [Finite T]
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = Nat.card T)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T))
    (hbound : ∀ J : Subgroup G,
      let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        Nat.card (Submodule (ZMod p) (V ⧸ L))) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  apply split_total_comparison_of_projected_count_bound Y ρ L hL hi he
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let Q := V ⧸ L
  let S := {K : Subgroup E // B ≤ K}
  let I := {J : Subgroup G // Y ≤ J}
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype I := Fintype.ofFinite _
  let f (K : S) : I := ⟨K.val.map SemidirectProduct.rightHom, (splitIntervalCoordinates Y ρ L hL K).property.1⟩
  have hb (J : I) : Nat.card {K // f K = J} ≤ Nat.card (Submodule F Q) := by
    let e : {K // f K = J} ≃ {K : S // K.val.map SemidirectProduct.rightHom = J.val} :=
      Equiv.subtypeEquivRight (fun K => ⟨fun h => congrArg Subtype.val h,
        fun h => Subtype.ext (show (f K).val = J.val from h)⟩)
    rw [Nat.card_congr e]
    exact hbound J.val
  have hs : Nat.card S ≤ Nat.card I * Nat.card (Submodule F Q) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
    calc
      _ ≤ ∑ _ : I, Nat.card (Submodule F Q) := Finset.sum_le_sum (fun j _ => hb j)
      _ = _ := by simp
  exact hs

/-- If the bottom moves at least two dimensions modulo its invariant
intersection, any exact-index comparison of the coprime projected interval
lifts to the full interval, irrespective of how many quotient factors act. -/
theorem split_coprime_comparison_of_bottom_moving_rank_ge_two
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hi : Y.index = Nat.card T)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T))
    (hm : 2 ≤ Module.finrank (ZMod p) (subgroup_average Y (quotientModuleAction ρ L hL)).ker) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let W := (subgroup_average Y β).ker
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype (Submodule F A) := Fintype.ofFinite _
  have hn := (Fact.out : p.Prime).coprime_iff_not_dvd.mp hc
  have hr : (Fintype.card Y : ZMod p) ≠ 0 := by
    intro hz
    apply hn
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    rw [← Nat.card_eq_fintype_card] at hd
    exact hd.trans (Y.card_mul_index ▸ Nat.dvd_mul_right (Nat.card Y) Y.index)
  have hj (J : Subgroup G) (hYJ : Y ≤ J) : (Y.relIndex J : ZMod p) ≠ 0 := by
    intro hz
    exact hn (((ZMod.natCast_eq_zero_iff _ _).mp hz).trans
      ((Subgroup.relIndex_dvd_index_of_le hYJ).trans Y.index_dvd_card))
  have hd : Module.finrank F A + Module.finrank F W = Module.finrank F Q :=
    Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel Y β hr)
  have hweight := card_submodule_mul_codimension_weights_le_of_moving_rank_ge_two hm hd.le
  exact split_total_comparison_of_uniform_projection_bounds Y ρ L (fun g _ => hL g) hi he
    (fun J => (mixed_projection_fiber_le_of_bottom_fixed_codimension_weights Y hr ρ L hL hj J).trans hweight)

/-- Lift the moving-rank comparison to a possibly nonsplit original extension. -/
theorem coprime_restricted_comparison_of_bottom_moving_rank_ge_two
    {G E V T : Type*} [Group G] [Finite G] [Group E] [Finite E] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ x ∈ B.map S.rightHom, t * x = g)
    (hi : ((B.map S.rightHom).subgroupOf P).index = Nat.card T)
    (he : Nat.card {J : Subgroup P // (B.map S.rightHom).subgroupOf P ≤ J} ≤ Nat.card (Subgroup T))
    (hL :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
      ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hm :
      let Y := (B.map S.rightHom).subgroupOf P
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
      let _ : Fintype Y := Fintype.ofFinite Y
      2 ≤ Module.finrank (ZMod p) (subgroup_average Y (quotientModuleAction ρ L hL)).ker) :
    let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let Y := (B.map S.rightHom).subgroupOf P
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let : Fintype Y := Fintype.ofFinite Y
  let A := Multiplicative V ⋊[linearActionMulAut ρ] P
  let : Finite A := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL₀, hindex, f, _⟩ := coprime_restricted_linear_interval S B P hc ht
  obtain ⟨hcard, hcount⟩ := split_coprime_comparison_of_bottom_moving_rank_ge_two hc Y ρ L hL hi he hm
  exact ⟨hcard.trans hindex, (Finite.card_le_of_embedding f).trans hcount⟩

/-- For two factors of coprime prime-power bottom indices, the moving-rank
hypothesis permits arbitrary actions of both factors. -/
theorem split_coprime_two_factor_comparison_of_bottom_moving_rank_ge_two
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) [Fintype (X.prod Z)]
    (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hm : 2 ≤ Module.finrank (ZMod p)
      (subgroup_average (X.prod Z) (quotientModuleAction ρ L hL)).ker) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun g _ => hL g)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  have hxz : X.index.Coprime Z.index := by
    rw [hi, hj]
    exact (hqr.pow _ _)
  obtain ⟨Q, hQ, hcard, hcount⟩ := coprime_product_comparison X Z hxz
    (prime_power (Fact.out : q.Prime) X hi) (prime_power (Fact.out : r.Prime) Z hj)
  let : Finite Q := Nat.finite_of_card_ne_zero (hcard.symm ▸ (X.prod Z).index_ne_zero_of_finite)
  exact ⟨Multiplicative (V ⧸ L) × Q, inferInstance,
    split_coprime_comparison_of_bottom_moving_rank_ge_two hc (X.prod Z) ρ L hL hcard.symm hcount hm⟩

end LeftToSolve.MO242299
