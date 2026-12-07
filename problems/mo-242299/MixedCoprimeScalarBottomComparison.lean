import MixedCoprimeDoubleMarkedComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

/-- A nontrivial scalar on the bottom has no nonzero fixed vectors in
any further coefficient quotient. All kernel coordinates have unit multiplicity. -/
theorem split_coprime_projection_fiber_le_of_nontrivial_bottom_scalar
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (hc : p.Coprime (Nat.card G))
    (Y J : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (y : Y) (c : ZMod p) (h₁ : c ≠ 1)
    (hscalar : ∀ v, quotientModuleAction ρ L hL y.val v = c • v) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun k _ => hL k)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L (fun k _ => hL k)
    (coprime_relative_index_cast_ne_zero hc Y) J]
  apply split_projection_coordinate_sum_le_of_unit_multiplicity
  intro z
  let H := z.val.val.1
  let D := z.val.val.2
  let σ := quotientModuleAction (ρ.comp H.subtype) D
    (fun t => z.val.property.2.2 t.val t.property)
  let A := linear_fixed_submodule (Y.subgroupOf H) σ
  let F := linear_fixed_submodule ⊤ σ
  let t : H := ⟨y.val, z.val.property.1 y.property⟩
  have ht (v : V ⧸ D) : σ t v = c • v := by
    obtain ⟨x, rfl⟩ := D.mkQ_surjective v
    have hh : L.mkQ (ρ y.val x) = c • L.mkQ x := hscalar (L.mkQ x)
    have hdiff : ρ y.val x - c • x ∈ L := (Submodule.Quotient.mk_eq_zero _).mp (by
      change L.mkQ _ = 0
      rw [map_sub, map_smul, hh, sub_self])
    change D.mkQ (ρ y.val x) = c • D.mkQ x
    rw [← map_smul]
    exact sub_eq_zero.mp (show D.mkQ (ρ y.val x) - D.mkQ (c • x) = 0 by
      rw [← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (z.val.property.2.1 hdiff))
  have hz (v : A) : v.val = 0 := by
    by_contra hn
    apply h₁
    apply smul_left_injective (ZMod p) hn
    change c • v.val = (1 : ZMod p) • v.val
    rw [one_smul, ← ht]
    exact v.property t y.property
  have htop : F.comap A.subtype = ⊤ := by
    apply top_unique
    intro v _
    change v.val ∈ F
    rw [hz v]
    exact F.zero_mem
  change Nat.card (A ⧸ F.comap A.subtype) = 1
  rw [htop]
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y => ?_⟩, ⟨0⟩⟩
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_top : v ∈ ⊤)).trans
    ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_top : w ∈ ⊤)).symm

/-- When the relative index is coprime to the field-unit order, a scalar
action trivial on the bottom is trivial throughout the projection. -/
theorem scalar_action_eq_one_of_relative_index_coprime_to_units
    {T V : Type*} [Group T] [AddCommGroup V] [Nontrivial V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Z J : Subgroup T) (hc : (Z.relIndex J).Coprime (p - 1))
    (ρ : T →* V ≃ₗ[ZMod p] V)
    (hZ : ∀ g ∈ Z, ρ g = 1)
    (hJ : ∀ g ∈ J, ∃ c : ZMod p, ∀ v, ρ g v = c • v) :
    ∀ g ∈ J, ρ g = 1 := by
  let F := ZMod p
  let η := extensionFieldUnitAction F F V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hη : Function.Injective η := by
    intro a b hab
    apply Units.ext
    apply smul_left_injective F hv
    exact DFunLike.congr_fun hab v
  have hrange (g : J) : ρ g.val ∈ η.range := by
    obtain ⟨c, h⟩ := hJ g.val g.property
    have hc₀ : c ≠ 0 := by
      intro hz
      apply hv
      apply (ρ g.val).injective
      simp [h, hz]
    refine ⟨Units.mk0 c hc₀, ?_⟩
    apply LinearEquiv.ext
    intro x
    exact (h x).symm
  let e := MonoidHom.ofInjective hη
  let ξ := e.symm.toMonoidHom.comp ((ρ.comp J.subtype).codRestrict η.range hrange)
  have he (g : J) : η (ξ g) = ρ g.val := by
    have hh := congrArg Subtype.val (e.apply_symm_apply
      (((ρ.comp J.subtype).codRestrict η.range hrange) g))
    exact hh
  have hk : Z.subgroupOf J ≤ ξ.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply hη
    exact (he g).trans ((hZ g.val hg).trans η.map_one.symm)
  have hidx : Nat.card ξ.range ∣ Z.relIndex J := by
    have hh := Subgroup.index_dvd_of_le hk
    rwa [Subgroup.index_ker ξ] at hh
  have hunit : Nat.card ξ.range ∣ p - 1 := by
    have hh := (Subgroup.card_dvd_of_le (show ξ.range ≤ ⊤ from le_top)).trans
      (Subgroup.card_top (G := (ZMod p)ˣ)).dvd
    rwa [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units] at hh
  have hcard : Nat.card ξ.range = 1 := Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hidx hunit)
  have ht : ξ.ker = ⊤ := Subgroup.index_eq_one.mp ((Subgroup.index_ker ξ).trans hcard)
  intro g hg
  let t : J := ⟨g, hg⟩
  have hmem : t ∈ ξ.ker := ht.ge (Subgroup.mem_top t)
  exact (he t).symm.trans ((congrArg η (MonoidHom.mem_ker.mp hmem)).trans η.map_one)

/-- A prime-power enlargement with prime absent from the field-unit order
acts trivially, contains a nontrivial scalar on the bottom, or contains
a nonscalar element. -/
theorem scalar_or_nonscalar_on_prime_power_overgroup
    {T V : Type*} [Group T] [Finite T] [AddCommGroup V] [Nontrivial V]
    {p r b : ℕ} [Fact p.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (Z J : Subgroup T) (hZJ : Z ≤ J) (hi : Z.index = r ^ b) (hr : ¬ r ∣ p - 1)
    (β : T →* V ≃ₗ[ZMod p] V) :
    (∀ g ∈ J, β g = 1) ∨
      (∃ g ∈ Z, ∃ c : ZMod p, c ≠ 1 ∧ ∀ v, β g v = c • v) ∨
      ∃ g ∈ J, ∀ c : ZMod p, Module.End.eigenspace (β g).toLinearMap c ≠ ⊤ := by
  classical
  by_cases hn : ∃ g ∈ J, ∀ c : ZMod p, Module.End.eigenspace (β g).toLinearMap c ≠ ⊤
  · exact Or.inr (Or.inr hn)
  · have hscalar (g : T) (hg : g ∈ J) : ∃ c : ZMod p, ∀ v, β g v = c • v := by
      by_contra! h
      apply hn
      refine ⟨g, hg, ?_⟩
      intro c he
      obtain ⟨v, hv⟩ := h c
      exact hv (Module.End.mem_eigenspace_iff.mp
        (he.symm ▸ (Submodule.mem_top : v ∈ ⊤)))
    by_cases hZ : ∀ g ∈ Z, β g = 1
    · have hrel : (Z.relIndex J).Coprime (p - 1) :=
        (((Fact.out : r.Prime).coprime_iff_not_dvd.mpr hr).pow_left b).coprime_dvd_left
          (hi ▸ Subgroup.relIndex_dvd_index_of_le hZJ)
      exact Or.inl (scalar_action_eq_one_of_relative_index_coprime_to_units Z J hrel β hZ hscalar)
    · push Not at hZ
      obtain ⟨g, hg, hne⟩ := hZ
      obtain ⟨c, h⟩ := hscalar g (hZJ hg)
      have h₁ : c ≠ 1 := by
        intro he
        apply hne
        apply LinearEquiv.ext
        intro v
        simpa [he] using h v
      exact Or.inr (Or.inl ⟨g, hg, c, h₁, h⟩)

/-- For a second prime absent from the field-unit order, every second
overgroup either provides a nonscalar element or has a cheap fiber
over the unchanged first projection. -/
theorem split_coprime_second_factor_fiber_bound_or_nonscalar_of_prime_power_index
    {U T V : Type*} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p r b : ℕ} [Fact p.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T)))
    (X : Subgroup U) (Z J : Subgroup T) (hZJ : Z ≤ J) (hi : Z.index = r ^ b)
    (hr : ¬ r ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 0 < Module.finrank (ZMod p) (V ⧸ L)) :
    (let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
     let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
     Nat.card {K : {K : Subgroup E // B ≤ K} //
       K.val.map SemidirectProduct.rightHom = X.prod J} ≤ Nat.card (Submodule (ZMod p) (V ⧸ L))) ∨
      ∃ g ∈ J, ∀ c : ZMod p, Module.End.eigenspace
        (quotientModuleAction ρ L hL (1, g)).toLinearMap c ≠ ⊤ := by
  classical
  let Q := V ⧸ L
  let : Nontrivial Q := Module.nontrivial_of_finrank_pos hd
  let β := (quotientModuleAction ρ L hL).comp (MonoidHom.inr U T)
  rcases scalar_or_nonscalar_on_prime_power_overgroup Z J hZJ hi hr β with h | h | h
  · exact Or.inl (split_coprime_product_fiber_le_of_trivial_second_action hc X Z J ρ L hL h)
  · obtain ⟨g, hg, c, h₁, h⟩ := h
    exact Or.inl (split_coprime_projection_fiber_le_of_nontrivial_bottom_scalar hc (X.prod Z) (X.prod J)
      ρ L hL ⟨(1, g), X.one_mem, hg⟩ c h₁ h)
  · exact Or.inr h

/-- The proper first-factor scalar preimage comparison for binary index
four and an arbitrary second prime-power index. -/
theorem split_coprime_binary_index_four_comparison_of_proper_scalar_preimage
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p r b : ℕ} [Fact p.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : (2 : ℕ).Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = 4) (hj : Z.index = r ^ b)
    (hq : 2 ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hX : X ≤ (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)))
    (hs : (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)) ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  by_cases hr : r ∣ p - 1
  · cases b with
    | zero =>
      apply split_coprime_binary_index_four_comparison_of_cheap_second_fibers
        hc hqr X Z hi hj hq ρ L hL hd hX hs
      right
      intro J hZJ
      have hZ : Z = ⊤ := Subgroup.index_eq_one.mp (hj.trans (pow_zero r))
      have he : J = Z := le_antisymm (le_top.trans hZ.ge) hZJ
      subst J
      exact Or.inl (split_bottom_projection_le_submodules hc (X.prod Z) ρ L (fun k _ => hL k))
    | succ b =>
      exact split_coprime_binary_index_four_comparison_of_two_scalar_units
        hc hqr X Z hi hj hq ρ L hL hd hX hs hr
  · apply split_coprime_binary_index_four_comparison_of_cheap_second_fibers
      hc hqr X Z hi hj hq ρ L hL hd hX hs
    right
    intro J hZJ
    exact split_coprime_second_factor_fiber_bound_or_nonscalar_of_prime_power_index
      hc X Z J hZJ hj hr ρ L hL ((by decide : 0 < 5).trans_le hd)

/-- Two coprime prime-power factor indices admit the comparison with a
proper first-factor scalar preimage whenever the first exponent is at
least two and the first prime divides the field-unit order. -/
theorem split_coprime_mixed_prime_power_comparison_of_proper_scalar_preimage
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 2)) (hj : Z.index = r ^ b)
    (hq : q ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hX : X ≤ (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)))
    (hs : (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)) ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  by_cases h : q = 2 ∧ a = 0
  · obtain ⟨rfl, rfl⟩ := h
    exact split_coprime_binary_index_four_comparison_of_proper_scalar_preimage
      hc hqr X Z hi hj hq ρ L hL hd hX hs
  · have hh : 2 ≤ a + 1 ∨ (a + 1 = 1 ∧ 3 ≤ q) := by
      have hq₂ := (Fact.out : q.Prime).two_le
      omega
    exact split_coprime_two_prime_power_comparison_of_proper_scalar_preimage
      hc hqr X Z hi hj hq ρ L hL hd hh hX hs

/-- A prime first index suffices when the second prime is absent from
the coefficient field's units, with arbitrary factor actions. -/
theorem split_coprime_prime_first_index_comparison_of_second_prime_not_dvd_units
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q) (hj : Z.index = r ^ b)
    (hq : q ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hr : ¬ r ∣ p - 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  apply split_coprime_prime_power_comparison_of_cheap_second_fibers hc hqr X Z hi hj hq ρ L hL hd
  intro J hJ
  exact split_coprime_second_factor_fiber_bound_or_nonscalar_of_prime_power_index
    hc X Z J hJ.le hj hr ρ L hL ((by decide : 0 < 5).trans_le hd)

/-- The proper first-factor scalar preimage comparison for a prime first index. -/
theorem split_coprime_prime_first_index_comparison_of_proper_scalar_preimage
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q) (hj : Z.index = r ^ b)
    (hq : q ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hX : X ≤ (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)))
    (hs : (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)) ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  by_cases hr : r ∣ p - 1
  · cases b with
    | zero =>
      apply split_coprime_prime_power_comparison_of_cheap_second_fibers hc hqr X Z hi hj hq ρ L hL hd
      intro J hJ
      have hZ : Z = ⊤ := Subgroup.index_eq_one.mp (hj.trans (pow_zero r))
      exact (hJ.not_ge (le_top.trans hZ.ge)).elim
    | succ b =>
      exact split_coprime_two_prime_power_comparison_of_two_scalar_units (a := 0)
        hc hqr X Z (hi.trans (pow_one q).symm) hj hq ρ L hL hd hX hs hr
  · exact split_coprime_prime_first_index_comparison_of_second_prime_not_dvd_units
      hc hqr X Z hi hj hq ρ L hL hd hr

/-- The proper first-factor scalar preimage comparison for every
positive first exponent and arbitrary second prime-power index. -/
theorem split_coprime_mixed_positive_prime_power_comparison_of_proper_scalar_preimage
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ b)
    (hq : q ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hX : X ≤ (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)))
    (hs : (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)) ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  cases a with
  | zero =>
    exact split_coprime_prime_first_index_comparison_of_proper_scalar_preimage
      hc hqr X Z (hi.trans (pow_one q)) hj hq ρ L hL hd hX hs
  | succ a =>
    exact split_coprime_mixed_prime_power_comparison_of_proper_scalar_preimage
      hc hqr X Z hi hj hq ρ L hL hd hX hs

end LeftToSolve.MO242299
