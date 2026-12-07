import MixedCoprimeScalarFirstComparison

open Module

namespace LeftToSolve.MO242299

/-- Swap the projected factors while retaining the coefficient module. -/
theorem lift_split_comparison_of_swapped_factors
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (X : Subgroup U) (Z : Subgroup T) (ρ : U × T →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (comparison :
      let f := (MulEquiv.prodComm : T × U ≃* U × T).toMonoidHom
      let ρ' := ρ.comp f
      let E' := Multiplicative V ⋊[linearActionMulAut ρ'] (T × U)
      let B' := splitCoordinateSubgroup (Z.prod X) ρ' L (fun k _ => hL (f k))
      ∃ (D : Type) (_ : Group D), Nat.card D = B'.index ∧
        Nat.card {K : Subgroup E' // B' ≤ K} ≤ Nat.card (Subgroup D)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let e : T × U ≃* U × T := MulEquiv.prodComm
  let f := e.toMonoidHom
  let ρ' := ρ.comp f
  let E' := Multiplicative V ⋊[linearActionMulAut ρ'] (T × U)
  let B₀ := splitCoordinateSubgroup ((X.prod Z).comap f) ρ' L (fun k _ => hL (f k))
  let B₁ := splitCoordinateSubgroup (Z.prod X) ρ' L (fun k _ => hL (f k))
  have hB : B₀ = B₁ := by
    ext x
    change (_ ∧ x.right.2 ∈ X ∧ x.right.1 ∈ Z) ↔
      (_ ∧ x.right.1 ∈ Z ∧ x.right.2 ∈ X)
    exact and_congr_right (fun _ => and_comm)
  apply lift_split_comparison_of_transitive_projection (X.prod Z) ρ L (fun k _ => hL k) f e.injective
  · intro g
    refine ⟨e.symm g, 1, (X.prod Z).one_mem, ?_⟩
    change e (e.symm g) * 1 = g
    rw [mul_one, e.apply_symm_apply]
  · change ∃ (D : Type) (_ : Group D), Nat.card D = B₀.index ∧
      Nat.card {K : Subgroup E' // B₀ ≤ K} ≤ Nat.card (Subgroup D)
    rw [hB]
    exact comparison

/-- A nonscalar first factor whose prime divides the field-unit order
admits the comparison whether or not its scalar preimage contains the bottom. -/
theorem split_coprime_mixed_prime_power_comparison_of_nonscalar_first
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ b)
    (hq : q ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hs : (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)) ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let β := quotientModuleAction ρ L hL
  let η := extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)
  let S := η.range.comap (β.comp (MonoidHom.inl U T))
  by_cases hX : X ≤ S
  · exact split_coprime_mixed_positive_prime_power_comparison_of_proper_scalar_preimage
      hc hqr X Z hi hj hq ρ L hL hd hX hs
  · have hco : X.index.Coprime Z.index := by
      rw [hi, hj]
      exact hqr.pow _ _
    apply split_coprime_two_prime_power_comparison_of_trivial_or_nonscalar_projections
      hc hqr X Z hi hj hq ρ L hL hd
    intro J hJ
    right
    apply exists_nonscalar_in_product_projection_outside_left_scalar_preimage
      X Z hco ρ L hL ((by decide : 0 < 5).trans_le hd) J hJ
    intro hJS
    apply hX
    intro x hx
    exact (hJS (hJ (show (x, (1 : T)) ∈ X.prod Z from ⟨hx, Z.one_mem⟩))).1

/-- With one prime dividing the coefficient field's unit order, two
positive prime-power factor indices admit comparison in relative
dimension at least five and with invariant bottom intersection. -/
theorem split_coprime_two_prime_power_comparison_of_one_scalar_unit
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ (b + 1))
    (hq : q ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let β := quotientModuleAction ρ L hL
  let η := extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)
  let S := η.range.comap (β.comp (MonoidHom.inl U T))
  by_cases hs : S = ⊤
  swap
  · exact split_coprime_mixed_prime_power_comparison_of_nonscalar_first
      hc hqr X Z hi hj hq ρ L hL hd hs
  have h₁ : (β.comp (MonoidHom.inl U T)).range ≤ η.range := by
    rintro x ⟨g, rfl⟩
    exact (show g ∈ S from hs.ge (Subgroup.mem_top g))
  by_cases hr : r ∣ p - 1
  swap
  · exact split_coprime_two_prime_power_comparison_of_scalar_first_image
      hc hqr X Z hi hj hq hr ρ L hL hd h₁
  let e : T × U ≃* U × T := MulEquiv.prodComm
  let f := e.toMonoidHom
  let ρ' := ρ.comp f
  let hL' (g : T × U) : ∀ v ∈ L, ρ' g v ∈ L := hL (f g)
  let S' := η.range.comap (β.comp (MonoidHom.inr U T))
  by_cases hs' : S' = ⊤
  · have h₂ : (β.comp (MonoidHom.inr U T)).range ≤ η.range := by
      rintro x ⟨g, rfl⟩
      exact (show g ∈ S' from hs'.ge (Subgroup.mem_top g))
    have hqcard : q ∣ Nat.card (U × T) := (show q ∣ X.index by rw [hi]; simp [pow_succ]).trans
      (X.index_dvd_card.trans (by rw [Nat.card_prod]; exact Nat.dvd_mul_right _ _))
    have hrcard : r ∣ Nat.card (U × T) := (show r ∣ Z.index by rw [hj]; simp [pow_succ]).trans
      (Z.index_dvd_card.trans (by rw [Nat.card_prod]; exact Nat.dvd_mul_left _ _))
    exact split_coprime_two_prime_power_comparison_of_scalar_factor_images_via_sylow
      (hc.coprime_dvd_right hqcard) (hc.coprime_dvd_right hrcard) hqr X Z hi hj ρ L hL h₁ h₂
  · have hc' : p.Coprime (Nat.card (T × U)) := by rwa [Nat.card_congr e.toEquiv]
    apply lift_split_comparison_of_swapped_factors X Z ρ L hL
    exact split_coprime_mixed_prime_power_comparison_of_nonscalar_first
      hc' hqr.symm Z X hj hi hr ρ' L hL' hd hs'

/-- The factor containing the prime that divides the field-unit order
may be either of the two factors. -/
theorem split_coprime_two_prime_power_comparison
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ (b + 1))
    (hunit : q ∣ p - 1 ∨ r ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  rcases hunit with hq | hr
  · exact split_coprime_two_prime_power_comparison_of_one_scalar_unit hc hqr X Z hi hj hq ρ L hL hd
  · let e : T × U ≃* U × T := MulEquiv.prodComm
    let f := e.toMonoidHom
    have hc' : p.Coprime (Nat.card (T × U)) := by rwa [Nat.card_congr e.toEquiv]
    exact lift_split_comparison_of_swapped_factors X Z ρ L hL
      (split_coprime_two_prime_power_comparison_of_one_scalar_unit hc' hqr.symm Z X hj hi hr
        (ρ.comp f) L (fun k => hL (f k)) hd)

/-- Transport the mixed prime-power comparison to the original
extension after restriction to a coprime transitive projected product. -/
theorem coprime_two_prime_power_projected_comparison
    {G E V U T : Type}
    [Group G] [Finite G] [Group E] [Finite E] [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ x ∈ B.map S.rightHom, t * x = g)
    (hqr : q.Coprime r) (hunit : q ∣ p - 1 ∨ r ∣ p - 1)
    (e : P ≃* U × T) (X : Subgroup U) (Z : Subgroup T)
    (hY : ((B.map S.rightHom).subgroupOf P).map e.toMonoidHom = X.prod Z)
    (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ (b + 1))
    (hL :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
      ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      5 ≤ Module.finrank (ZMod p) (V ⧸ L)) :
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Y := (B.map S.rightHom).subgroupOf P
  let L : Submodule F V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let A := Multiplicative V ⋊[linearActionMulAut ρ] P
  let : Finite A := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let f := e.symm.toMonoidHom
  let ρ' := ρ.comp f
  let A' := Multiplicative V ⋊[linearActionMulAut ρ'] (U × T)
  let C₀ := splitCoordinateSubgroup (Y.comap f) ρ' L (fun k _ => hL (f k))
  let C₁ := splitCoordinateSubgroup (X.prod Z) ρ' L (fun k _ => hL (f k))
  have hY' : Y.comap f = X.prod Z :=
    (Subgroup.map_equiv_eq_comap_symm' e Y).symm.trans hY
  have he : C₀ = C₁ := by
    ext x
    change (_ ∧ x.right ∈ Y.comap f) ↔ (_ ∧ x.right ∈ X.prod Z)
    rw [hY']
  have hc' : p.Coprime (Nat.card (U × T)) := by rwa [← Nat.card_congr e.toEquiv]
  have hm := split_coprime_two_prime_power_comparison
    hc' hqr X Z hi hj hunit ρ' L (fun k => hL (f k)) hd
  have hC : ∃ (D : Type) (_ : Group D), Nat.card D = C₀.index ∧
      Nat.card {J : Subgroup A' // C₀ ≤ J} ≤ Nat.card (Subgroup D) := by
    rw [he]
    exact hm
  obtain ⟨D, _, hcard, hcount⟩ :=
    lift_split_comparison_of_transitive_projection Y ρ L (fun g _ => hL g) f e.symm.injective
      (fun g => ⟨e g, 1, Y.one_mem, (mul_one _).trans (e.symm_apply_apply g)⟩) hC
  obtain ⟨_, hindex, i, _⟩ := coprime_restricted_linear_interval S B P hc ht
  exact ⟨D, inferInstance, hcard.trans hindex, (Finite.card_le_of_embedding i).trans hcount⟩

end LeftToSolve.MO242299
