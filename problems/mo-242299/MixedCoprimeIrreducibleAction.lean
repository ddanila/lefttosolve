import MixedCoprimeQuadraticMarks

open scoped commutatorElement
open Module

namespace LeftToSolve.MO242299
universe u

/-- A noncommutative nilpotent group has a nonidentity commutator in
its center, by lifting a nonidentity central element of the quotient. -/
private theorem nilpotent_commutative_of_trivial_central_commutators {G : Type*}
    [Group G] [Group.IsNilpotent G]
    (h : ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G → ⁅x, y⁆ = 1) : IsMulCommutative G := by
  let Z := Subgroup.center G
  let q := QuotientGroup.mk' Z
  by_cases hZ : Z = ⊤
  · exact ⟨⟨fun a b => (Subgroup.mem_center_iff.mp
      (show b ∈ Z from hZ.symm ▸ Subgroup.mem_top b)) a⟩⟩
  have : Nontrivial (G ⧸ Z) := by
    by_contra! h
    exact hZ (QuotientGroup.subsingleton_iff.mp h)
  let : Group.IsNilpotent (G ⧸ Z) := Group.nilpotent_of_surjective q (QuotientGroup.mk'_surjective Z)
  obtain ⟨z, hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (Group.IsNilpotent.center_ne_bot (G ⧸ Z))
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective Z z.val
  have hxc : x ∈ Z := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply commutatorElement_eq_one_iff_mul_comm.mp
    apply h
    apply (QuotientGroup.eq_one_iff ⁅y, x⁆).mp
    change q ⁅y, x⁆ = 1
    rw [map_commutatorElement, hx]
    exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp z.property) (q y))
  exact (hz (Subtype.ext (hx.symm.trans ((QuotientGroup.eq_one_iff x).mpr hxc)))).elim

/-- An irreducible finite action of a nilpotent group has cyclic image
when the group order is coprime to the coefficient dimension, or when that
dimension is prime and the group order is coprime to the field-unit order. -/
theorem cyclic_range_and_card_dvd_of_irreducible_nilpotent_action
    {G V : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    [AddCommGroup V] [Finite V] [Nontrivial V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (ρ : G →* V ≃ₗ[ZMod p] V)
    (hc : (Nat.card G).Coprime (Module.finrank (ZMod p) V) ∨
      (Module.finrank (ZMod p) V).Prime ∧ (Nat.card G).Coprime (p - 1))
    (hirr : ∀ D : Submodule (ZMod p) V, (∀ g, ∀ v ∈ D, ρ g v ∈ D) → D = ⊥ ∨ D = ⊤) :
    IsCyclic ρ.range ∧ Nat.card ρ.range ∣ p ^ Module.finrank (ZMod p) V - 1 := by
  classical
  let F := ZMod p
  let H := ρ.range
  let : Finite H := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  let : Group.IsNilpotent H := Group.nilpotent_of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  let π : Representation F H V := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp H.subtype
  let R := MonoidAlgebra F H
  let M := π.asModule
  let K := Module.End R M
  let : Nontrivial M := ‹Nontrivial V›
  let : Finite M := ‹Finite V›
  let : Module F M := π.instModuleAsModule
  let : IsScalarTower F R M := by
    change IsScalarTower F (MonoidAlgebra F H) π.asModule
    infer_instance
  let : IsSimpleModule R M := by
    rw [isSimpleModule_iff]
    refine { eq_bot_or_eq_top := fun T => ?_ }
    let P := Subrepresentation.ofSubmodule' (ρ := π) T
    have hh := hirr P.toSubmodule (fun g v hv => P.apply_mem_toSubmodule (ρ.rangeRestrict g) hv)
    rcases hh with h | h
    · left
      apply bot_unique
      intro v hv
      have hh : v ∈ P.toSubmodule := hv
      rwa [h] at hh
    · right
      apply top_unique
      intro v _
      have ht (w : V) : w ∈ P.toSubmodule := h.symm ▸ (Submodule.mem_top : w ∈ ⊤)
      exact ht (show V from v)
  let : Finite K := Finite.of_injective (fun f : K => (f : M → M)) DFunLike.coe_injective
  let : Field K := littleWedderburn K
  let : Module K M := Module.End.applyModule
  let : SMulCommClass R F M := inferInstance
  let : Algebra F K := Module.End.instAlgebra F R M
  let : IsScalarTower F K M := ⟨fun _ _ _ => rfl⟩
  have hdim : Module.finrank K M ∣ Module.finrank F V :=
    ⟨Module.finrank F K, (Module.finrank_mul_finrank F K M).symm.trans (Nat.mul_comm _ _)⟩
  let δ : H →* M ≃ₗ[K] M :=
    { toFun := fun g =>
        { toFun := g.val
          invFun := g.val.symm
          left_inv := g.val.symm_apply_apply
          right_inv := g.val.apply_symm_apply
          map_add' := g.val.map_add
          map_smul' := fun k v => by
            have hh := k.map_smul (MonoidAlgebra.single g (1 : F)) v
            rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul] at hh
            exact hh.symm }
      map_one' := by ext v; rfl
      map_mul' := by intro x y; ext v; rfl }
  have hδ : Function.Injective δ := by
    intro x y he
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    exact DFunLike.congr_fun he (show M from v)
  let det : H →* Kˣ := LinearEquiv.det.comp δ
  have hz (x y : H) (hxy : ⁅x, y⁆ ∈ Subgroup.center H) : ⁅x, y⁆ = 1 := by
    let z := ⁅x, y⁆
    let c : K := MonoidAlgebra.equivariantOfLinearOfComm
      (show M →ₗ[F] M from z.val.toLinearMap) (fun g v => by
        rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
        exact (DFunLike.congr_fun (congrArg Subtype.val ((Subgroup.mem_center_iff.mp hxy) g)) v).symm)
    have hdet : det z = 1 := by
      change det ⁅x, y⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    have hdet' : LinearMap.det ((δ z).toLinearMap) = 1 := by
      have hh := congrArg (fun u : Kˣ => (u : K)) hdet
      change (↑(LinearEquiv.det (δ z)) : K) = (↑(1 : Kˣ) : K) at hh
      simpa only [LinearEquiv.coe_det, Units.val_one] using hh
    have hscalar : (δ z).toLinearMap = c • LinearMap.id := by
      ext v
      rfl
    rw [hscalar, LinearMap.det_smul, LinearMap.det_id, mul_one] at hdet'
    have hpow (n : ℕ) (hn : c ^ n = 1) : z ^ n = 1 := by
      apply hδ
      rw [map_pow, map_one]
      let f : (M ≃ₗ[K] M) →* Module.End K M := LinearEquiv.automorphismGroup.toLinearMapMonoidHom
      apply LinearEquiv.toLinearMap_injective
      change f ((δ z) ^ n) = f 1
      rw [map_pow, map_one]
      change ((δ z).toLinearMap) ^ n = 1
      rw [hscalar, ← algebraMap_end_eq_smul_id, ← map_pow, hn, map_one]
    have hcard := Subgroup.card_range_dvd ρ
    rcases hc with hcop | ⟨hprime, hunit⟩
    · have h := (hcop.coprime_dvd_left hcard).coprime_dvd_right hdim
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (h.gcd_eq_one ▸
        Nat.dvd_gcd (orderOf_dvd_natCard z) (orderOf_dvd_iff_pow_eq_one.mpr (hpow _ hdet'))))
    rcases (Nat.dvd_prime hprime).mp hdim with hone | hfull
    · exact (pow_one z).symm.trans (hpow 1 (by simpa only [hone] using hdet'))
    have hFdim : Module.finrank F K = 1 := by
      have ht := Module.finrank_mul_finrank F K M
      change Module.finrank F K * Module.finrank K M = Module.finrank F V at ht
      rw [hfull] at ht
      exact Nat.eq_of_mul_eq_mul_right hprime.pos (ht.trans (one_mul _).symm)
    let : Fintype K := Fintype.ofFinite _
    have hKcard : Fintype.card K = p := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F), hFdim, pow_one]
      rw [Nat.card_eq_fintype_card, ZMod.card]
    have hcne : c ≠ 0 := by
      intro hzero
      obtain ⟨v, hv⟩ := exists_ne (0 : M)
      have hzv := DFunLike.congr_fun hscalar v
      rw [hzero, zero_smul] at hzv
      exact hv ((δ z).injective (hzv.trans (map_zero (δ z)).symm))
    have hunitpow : c ^ (p - 1) = 1 := by
      have h := FiniteField.pow_card_sub_one_eq_one c hcne
      exact (congrArg (fun n : ℕ => c ^ (n - 1)) hKcard).symm.trans h
    have h := hunit.coprime_dvd_left hcard
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (h.gcd_eq_one ▸
      Nat.dvd_gcd (orderOf_dvd_natCard z) (orderOf_dvd_iff_pow_eq_one.mpr (hpow _ hunitpow))))
  let : IsMulCommutative H := nilpotent_commutative_of_trivial_central_commutators hz
  let c (z : H) : K := MonoidAlgebra.equivariantOfLinearOfComm
    (show M →ₗ[F] M from z.val.toLinearMap) (fun g v => by
      rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
      exact DFunLike.congr_fun (congrArg Subtype.val (IsMulCommutative.is_comm.comm z g)) v)
  let f : H →* K :=
    { toFun := c
      map_one' := by ext v; rfl
      map_mul' := by intro x y; ext v; rfl }
  let χ : H →* Kˣ :=
    { toFun := fun x => ⟨f x, f x⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
        by rw [← map_mul, inv_mul_cancel, map_one]⟩
      map_one' := Units.ext (map_one f)
      map_mul' := fun x y => Units.ext (map_mul f x y) }
  have hχ : Function.Injective χ := by
    intro x y h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    exact DFunLike.congr_fun (congrArg Units.val h) (show M from v)
  refine ⟨isCyclic_of_injective χ hχ, ?_⟩
  have hKcard : Nat.card K = p ^ Module.finrank F K := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
  have hKdim : Module.finrank F K ∣ Module.finrank F V :=
    ⟨Module.finrank K M, (Module.finrank_mul_finrank F K M).symm⟩
  have he : Nat.card H = Nat.card χ.range :=
    Nat.card_congr (Equiv.ofBijective χ.rangeRestrict
      ⟨fun _ _ h => hχ (congrArg Subtype.val h), χ.rangeRestrict_surjective⟩)
  have hdiv : Nat.card H ∣ Nat.card Kˣ := he ▸ Subgroup.card_subgroup_dvd_card χ.range
  rw [Nat.card_units, hKcard] at hdiv
  exact hdiv.trans (Nat.pow_sub_one_dvd_pow_sub_one p hKdim)

/-- Coprimality with the coefficient dimension implies cyclicity of an
irreducible nilpotent image. -/
theorem isCyclic_range_of_irreducible_nilpotent_action_of_coprime_finrank
    {G V : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    [AddCommGroup V] [Finite V] [Nontrivial V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (ρ : G →* V ≃ₗ[ZMod p] V)
    (hc : (Nat.card G).Coprime (Module.finrank (ZMod p) V))
    (hirr : ∀ D : Submodule (ZMod p) V, (∀ g, ∀ v ∈ D, ρ g v ∈ D) → D = ⊥ ∨ D = ⊤) :
    IsCyclic ρ.range :=
  (cyclic_range_and_card_dvd_of_irreducible_nilpotent_action ρ (Or.inl hc) hirr).1

/-- For an invariant four-dimensional coefficient quotient, every action
coprime to the characteristic and field-unit order admits the comparison
over a product of two coprime prime-power projected groups. -/
theorem split_coprime_two_prime_comparison_four_of_invariant_bottom
    {A B : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (A × B)
    let B₀ := splitCoordinateSubgroup (X.prod Z) ρ L (fun g _ => hL g)
    ∃ (M : Type u) (_ : Group M), Nat.card M = B₀.index ∧
      Nat.card {U : Subgroup E // B₀ ≤ U} ≤ Nat.card (Subgroup M) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let K := GaloisField p 2
  let β := quotientModuleAction ρ L hL
  let Y := X.prod Z
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Nontrivial Q := nontrivial_of_finrank_pos (R := F) (hd.symm ▸ (by decide : 0 < 4))
  obtain ⟨hT, _, e, _⟩ := two_prime_interval_model_preserves_character (K := K) hqr hA hB
    X Z hi hj (1 : A →* Kˣ) (1 : B →* Kˣ) (MonoidHom.one_comp _) (MonoidHom.one_comp _)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
  let M := Multiplicative Q × T
  by_cases hY : β.comp Y.subtype = 1
  swap
  · exact ⟨M, inferInstance, split_coprime_comparison_four_of_active_bottom hc hu Y ρ L hL hd hY
      hT.symm (Finite.card_le_of_embedding e)⟩
  have hpodd := (Fact.out : p.Prime).eq_two_or_odd
  by_cases hp : 5 ≤ p
  · by_cases hirr : ∀ D : Submodule F Q, (∀ g, ∀ v ∈ D, β g v ∈ D) → D = ⊥ ∨ D = ⊤
    · let : Group.IsNilpotent A := hA.isNilpotent
      let : Group.IsNilpotent B := hB.isNilpotent
      have h₂ : 2 ∣ p - 1 := by omega
      have hcop : (Nat.card (A × B)).Coprime (Module.finrank F Q) := by
        rw [hd, show 4 = 2 ^ 2 by decide]
        exact (hu.coprime_dvd_right h₂).pow_right _
      let : IsCyclic β.range := isCyclic_range_of_irreducible_nilpotent_action_of_coprime_finrank β hcop hirr
      exact split_coprime_two_prime_comparison_four_of_cyclic_image_trivial_bottom
        hp hc hu hqr hA hB X Z hi hj ρ L hL hd hY
    · push Not at hirr
      obtain ⟨D, hDi, hD₀, hD₁⟩ := hirr
      exact split_coprime_two_prime_comparison_four_of_reducible_action_trivial_bottom
        hp hc hu hqr hA hB X Z hi hj ρ L hL hd D hD₀ hD₁ hDi hY
  have hplanes (J : Subgroup (A × B)) :
      let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
      p = 2 ∨ saturatedMovingPlaneCount ρ L J ≤ 2 := by
    let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    by_cases h₂ : p = 2
    · exact Or.inl h₂
    right
    have h₃ : p = 3 := by have := (Fact.out : p.Prime).two_le; omega
    by_contra! hbad
    let θ := β.comp J.subtype
    have hcard : Nat.card θ.range ∣ p + 1 :=
      card_projection_image_dvd_prime_add_one_of_quadratic_mark hc hu ρ L hL hd J hbad
    have hdiv : Nat.card J ∣ Nat.card (A × B) :=
      (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := A × B)).dvd
    have hcop : (Nat.card J).Coprime (p + 1) := by
      have h := hu.coprime_dvd_left hdiv
      rw [h₃] at h ⊢
      exact h.pow_right 2
    have hh : Nat.card θ.range = 1 :=
      Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Subgroup.card_range_dvd θ) hcard)
    have htriv := MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp hh)
    obtain ⟨v, hv⟩ := exists_ne (0 : Q)
    have hfixed (g : A × B) (hg : g ∈ J) : β g v = v :=
      DFunLike.congr_fun (DFunLike.congr_fun htriv (⟨g, hg⟩ : J)) v
    have hle := saturated_moving_plane_count_le_one_of_fixed_vector_four hc hu ρ L hL hd J hv hfixed
    omega
  exact ⟨M, inferInstance, split_coprime_comparison_of_relative_dimension_ge_four hc hu Y ρ L (fun g _ => hL g)
    hd.ge (fun J _ _ => hplanes J) hT.symm (Finite.card_le_of_embedding e)⟩

/-- The invariant-bottom dimension-four comparison lifts through a coprime
transitive projected product even when the original extension is nonsplit. -/
theorem coprime_two_prime_projected_comparison_four_of_invariant_bottom
    {G E V A B : Type} [Group G] [Finite G] [Group E] [Finite E]
    [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (H : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P)) (hu : (Nat.card P).Coprime (p - 1))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ x ∈ H.map S.rightHom, t * x = g)
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (e : P ≃* A × B) (X : Subgroup A) (Z : Subgroup B)
    (hY : ((H.map S.rightHom).subgroupOf P).map e.toMonoidHom = X.prod Z)
    (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (hL :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (H.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
      ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (H.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4):
    ∃ (M : Type) (_ : Group M), Nat.card M = H.index ∧
      Nat.card {U : Subgroup E // H ≤ U} ≤ Nat.card (Subgroup M) := by
  let F := ZMod p
  let Y := (H.map S.rightHom).subgroupOf P
  let L : Submodule F V := AddSubgroup.toZModSubmodule p (M := V) (H.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let A₀ := Multiplicative V ⋊[linearActionMulAut ρ] P
  let : Finite A₀ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let f := e.symm.toMonoidHom
  let ρ' := ρ.comp f
  let A' := Multiplicative V ⋊[linearActionMulAut ρ'] (A × B)
  let C₀ := splitCoordinateSubgroup (Y.comap f) ρ' L (fun k _ => hL (f k))
  let C₁ := splitCoordinateSubgroup (X.prod Z) ρ' L (fun k _ => hL (f k))
  have hY' : Y.comap f = X.prod Z :=
    (Subgroup.map_equiv_eq_comap_symm' e Y).symm.trans hY
  have he : C₀ = C₁ := by
    ext x
    change (_ ∧ x.right ∈ Y.comap f) ↔ (_ ∧ x.right ∈ X.prod Z)
    rw [hY']
  have hc' : p.Coprime (Nat.card (A × B)) := by rwa [← Nat.card_congr e.toEquiv]
  have hu' : (Nat.card (A × B)).Coprime (p - 1) := by rwa [← Nat.card_congr e.toEquiv]
  have hm := split_coprime_two_prime_comparison_four_of_invariant_bottom
    hc' hu' hqr hA hB X Z hi hj ρ' L (fun k => hL (f k)) hd
  have hC : ∃ (M : Type) (_ : Group M), Nat.card M = C₀.index ∧
      Nat.card {J : Subgroup A' // C₀ ≤ J} ≤ Nat.card (Subgroup M) := by
    rw [he]
    exact hm
  obtain ⟨M, _, hcard, hcount⟩ :=
    lift_split_comparison_of_transitive_projection Y ρ L (fun g _ => hL g) f e.symm.injective
      (fun g => ⟨e g, 1, Y.one_mem, (mul_one _).trans (e.symm_apply_apply g)⟩) hC
  obtain ⟨_, hindex, i, _⟩ := coprime_restricted_linear_interval S H P hc ht
  exact ⟨M, inferInstance, hcard.trans hindex, (Finite.card_le_of_embedding i).trans hcount⟩

end LeftToSolve.MO242299
