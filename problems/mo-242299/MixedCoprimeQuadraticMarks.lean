import MixedCoprimeQuadraticModel

open Module

namespace LeftToSolve.MO242299
universe u

/-- An elementary prime-power model with its specified number of coordinates
can carry a cyclic character trivial on the bottom. -/
theorem prime_power_interval_model_preserves_character
    {G C K : Type*} [Group G] [Finite G] [Group C] [IsCyclic C] [Field K] [Finite K]
    {q a : ℕ} [Fact q.Prime] (hG : IsPGroup q G) (Y : Subgroup G) (hi : Y.index = q ^ a)
    (χ : G →* C) (hY : χ.comp Y.subtype = 1) (hq : χ ≠ 1 → q ∣ Nat.card K - 1) :
    let T := Multiplicative (Fin a → ZMod q)
    ∃ (γ : T →* Kˣ) (e : {J : Subgroup G // Y ≤ J} ↪ Subgroup T),
      ∀ J, χ.comp J.val.subtype ≠ 1 → γ.comp (e J).subtype ≠ 1 := by
  by_cases hχ : χ = 1
  · obtain ⟨e, _⟩ := prime_power_interval_rank_embedding Y hi
    exact ⟨1, e, fun _ h => (h (by rw [hχ]; rfl)).elim⟩
  have ha : a ≠ 0 := by
    intro ha
    have htop : Y = ⊤ := Subgroup.index_eq_one.mp (by simpa [ha] using hi)
    apply hχ
    apply MonoidHom.ext
    intro g
    exact DFunLike.congr_fun hY (⟨g, htop.symm ▸ Subgroup.mem_top g⟩ : Y)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units (K := K) (hq hχ)
  obtain ⟨e, he⟩ := prime_power_interval_embedding_preserves_cyclic_mark hG Y hi χ hY ψ (fun _ => hψ)
  let A := Multiplicative ((Fin b → ZMod q) × ZMod q)
  let pr : A →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let f : ((Fin b → ZMod q) × ZMod q) ≃ₗ[ZMod q] (Fin (b + 1) → ZMod q) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Fintype.card_fin, Module.finrank_self])
  let m := f.toAddEquiv.toMultiplicative
  let γ := (ψ.comp pr).comp m.symm.toMonoidHom
  refine ⟨γ, e.trans m.mapSubgroup.toEquiv.toEmbedding, fun J hJ h => he J hJ ?_⟩
  apply MonoidHom.ext
  intro x
  have hx : m x.val ∈ (e J).map m.toMonoidHom := Subgroup.mem_map.mpr ⟨x.val, x.property, rfl⟩
  have hh := DFunLike.congr_fun h (⟨m x.val, hx⟩ : (e J).map m.toMonoidHom)
  change ψ (pr (m.symm (m x.val))) = 1 at hh
  change ψ (pr x.val) = 1
  simpa only [MulEquiv.symm_apply_apply] using hh

private theorem product_character_trivial_iff {A B C : Type*}
    [Group A] [Group B] [CommGroup C] (f : A →* C) (g : B →* C)
    (X : Subgroup A) (Z : Subgroup B) :
    (f.coprod g).comp (X.prod Z).subtype = 1 ↔ f.comp X.subtype = 1 ∧ g.comp Z.subtype = 1 := by
  constructor
  · intro h
    constructor
    · apply MonoidHom.ext
      intro x
      have hh := DFunLike.congr_fun h (⟨(x.val, 1), ⟨x.property, Z.one_mem⟩⟩ : X.prod Z)
      change f x.val * g 1 = 1 at hh
      simpa only [map_one, mul_one, MonoidHom.comp_apply, Subgroup.subtype_apply,
        MonoidHom.one_apply] using hh
    · apply MonoidHom.ext
      intro z
      have hh := DFunLike.congr_fun h (⟨(1, z.val), ⟨X.one_mem, z.property⟩⟩ : X.prod Z)
      change f 1 * g z.val = 1 at hh
      simpa only [map_one, one_mul, MonoidHom.comp_apply, Subgroup.subtype_apply,
        MonoidHom.one_apply] using hh
  · rintro ⟨h₁, h₂⟩
    apply MonoidHom.ext
    intro x
    have h₁' : f x.val.1 = 1 := DFunLike.congr_fun h₁ (⟨x.val.1, x.property.1⟩ : X)
    have h₂' : g x.val.2 = 1 := DFunLike.congr_fun h₂ (⟨x.val.2, x.property.2⟩ : Z)
    change f x.val.1 * g x.val.2 = 1
    rw [h₁', h₂', one_mul]

/-- Factorwise character marks combine over a direct product of coprime
prime-power intervals. A nontrivial source mark stays nontrivial. -/
theorem two_prime_interval_model_preserves_character
    {A B C K : Type*} [Group A] [Finite A] [Group B] [Finite B] [CommGroup C] [IsCyclic C]
    [Field K] [Finite K] {q r a b : ℕ} [Fact q.Prime] [Fact r.Prime]
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (χA : A →* C) (χB : B →* C)
    (hX : χA.comp X.subtype = 1) (hZ : χB.comp Z.subtype = 1)
    (hq : χA ≠ 1 → q ∣ Nat.card K - 1) (hr : χB ≠ 1 → r ∣ Nat.card K - 1) :
    let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
    Nat.card T = (X.prod Z).index ∧
    ∃ (γ : T →* Kˣ) (e : {J : Subgroup (A × B) // X.prod Z ≤ J} ↪ Subgroup T),
      ∀ J, (χA.coprod χB).comp J.val.subtype ≠ 1 → γ.comp (e J).subtype ≠ 1 := by
  let T₁ := Multiplicative (Fin a → ZMod q)
  let T₂ := Multiplicative (Fin b → ZMod r)
  let T := T₁ × T₂
  have hco : X.index.Coprime Z.index := by
    rw [hi, hj]
    exact hqr.pow _ _
  obtain ⟨γ₁, e₁, he₁⟩ := prime_power_interval_model_preserves_character hA X hi χA hX hq
  obtain ⟨γ₂, e₂, he₂⟩ := prime_power_interval_model_preserves_character hB Z hj χB hZ hr
  let i := coprime_product_interval_equiv X Z hco
  let k (z : Subgroup T₁ × Subgroup T₂) : Subgroup T := z.1.prod z.2
  have hk : Function.Injective k := by
    intro x y he
    apply Prod.ext
    · ext t
      have ht := SetLike.ext_iff.mp he (t, (1 : T₂))
      change (t ∈ x.1 ∧ (1 : T₂) ∈ x.2) ↔ (t ∈ y.1 ∧ (1 : T₂) ∈ y.2) at ht
      simpa only [Subgroup.one_mem, and_true] using ht
    · ext t
      have ht := SetLike.ext_iff.mp he ((1 : T₁), t)
      change ((1 : T₁) ∈ x.1 ∧ t ∈ x.2) ↔ ((1 : T₁) ∈ y.1 ∧ t ∈ y.2) at ht
      simpa only [Subgroup.one_mem, true_and] using ht
  let e : {J : Subgroup (A × B) // X.prod Z ≤ J} ↪ Subgroup T :=
    i.symm.toEmbedding.trans ((e₁.prodMap e₂).trans ⟨k, hk⟩)
  let γ := γ₁.coprod γ₂
  have hcard : Nat.card T = (X.prod Z).index := by
    change Nat.card (Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)) = _
    rw [Nat.card_prod, Subgroup.index_prod, hi, hj]
    change Nat.card (Fin a → ZMod q) * Nat.card (Fin b → ZMod r) = _
    simp [Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨hcard, γ, e, fun J hJ h => ?_⟩
  let j := i.symm J
  have hj : J.val = j.1.val.prod j.2.val :=
    (congrArg Subtype.val (i.apply_symm_apply J)).symm.trans rfl
  change γ.comp ((e₁ j.1).prod (e₂ j.2)).subtype = 1 at h
  have h' := (product_character_trivial_iff γ₁ γ₂ _ _).mp h
  apply hJ
  rw [hj]
  exact (product_character_trivial_iff χA χB _ _).mpr
    ⟨not_not.mp (fun hn => he₁ j.1 hn h'.1), not_not.mp (fun hn => he₂ j.2 hn h'.2)⟩

/-- A nonzero fixed vector in the original coefficient quotient leaves
at most one invariant moving plane in a dimension-four projection. -/
theorem saturated_moving_plane_count_le_one_of_fixed_vector_four
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (J : Subgroup G) [Fintype (⊤ : Subgroup J)]
    {v : V ⧸ L} (hv : v ≠ 0) (hfix : ∀ g ∈ J, quotientModuleAction ρ L hL g v = v) :
    saturatedMovingPlaneCount ρ L J ≤ 1 := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule (⊤ : Subgroup J) τ
  let I := {D : Submodule F (V ⧸ M) // D ≤ W ∧ Module.finrank F D = 2 ∧ ∀ g, ∀ w ∈ D, τ g w ∈ D}
  change Nat.card I ≤ 1
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hM : L = M := le_antisymm (le_invariantSpan _ _)
    (invariantSpan_le _ le_rfl (fun g => hL g.val))
  let e := L.quotEquivOfEq M hM
  have he (g : J) (w : V ⧸ L) : e (quotientModuleAction ρ L hL g.val w) = τ g (e w) := by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective w
    rfl
  have hvA : e v ∈ A := fun g _ => (he g v).symm.trans (congrArg e (hfix g.val g.property))
  have hA : 0 < Module.finrank F A := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hh := Submodule.finrank_eq_zero.mp hz
    have hzero : e v = 0 := by simpa [hh] using hvA
    exact hv (e.injective (hzero.trans (map_zero e).symm))
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hcJ := hc.coprime_dvd_right hdiv
  have huJ := hu.coprime_dvd_left hdiv
  have hsum : Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) :=
    Submodule.finrank_add_eq_of_isCompl
      (isCompl_fixed_averaging_kernel ⊤ τ (top_card_cast_ne_zero_of_coprime hcJ))
  have hdim : Module.finrank F (V ⧸ M) = 4 := e.finrank_eq.symm.trans hd
  have hsmall : Module.finrank F W ≤ 3 := by omega
  have hI (D : I) : D.val = W := by
    rcases small_moving_invariant_submodule_eq_bot_or_top hcJ huJ τ hsmall D.val
      D.property.1 D.property.2.2 with he | he
    · have hdim := D.property.2.1
      rw [he, finrank_bot] at hdim
      contradiction
    · exact he
  simpa using Nat.card_le_card_of_injective (fun _ : I => ()) (fun D E _ =>
    Subtype.ext ((hI D).trans (hI E).symm))

private theorem exists_factor_mark_of_nontrivial {G C : Type*}
    [Group G] [Group C] [Finite C] {q n : ℕ} [Fact q.Prime]
    (hG : IsPGroup q G) (χ : G →* C) (hcard : Nat.card C ∣ n) (hχ : χ ≠ 1) : q ∣ n := by
  by_contra hn
  apply hχ
  apply MonoidHom.ext
  intro g
  have h₁ := orderOf_map_dvd χ g
  have h₂ := (orderOf_dvd_natCard (χ g)).trans hcard
  have hh := hG.orderOf_coprime ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr hn) g
  exact orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp (hh.gcd_eq_one ▸ Nat.dvd_gcd h₁ h₂))

/-- Two cyclic factor characters that detect the exceptional fibers
supply the marks in an exact-index quadratic comparison. -/
theorem split_coprime_two_prime_comparison_four_of_detecting_character_marks
    {A B C : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [CommGroup C] [IsCyclic C] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hp : 5 ≤ p) (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (χA : A →* C) (χB : B →* C)
    (hX : χA.comp X.subtype = 1) (hZ : χB.comp Z.subtype = 1)
    (hmarkA : χA ≠ 1 → q ∣ p ^ 2 - 1) (hmarkB : χB ≠ 1 → r ∣ p ^ 2 - 1)
    (hdetect : ∀ J : {J : Subgroup (A × B) // X.prod Z ≤ J},
      let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
      2 < saturatedMovingPlaneCount ρ L J.val → (χA.coprod χB).comp J.val.subtype ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (A × B)
    let B₀ := splitCoordinateSubgroup (X.prod Z) ρ L (fun g _ => hL g)
    ∃ (M : Type u) (_ : Group M), Nat.card M = B₀.index ∧
      Nat.card {U : Subgroup E // B₀ ≤ U} ≤ Nat.card (Subgroup M) := by
  let F := ZMod p
  let K := GaloisField p 2
  let Y := X.prod Z
  have hK : Module.finrank F K = 2 := GaloisField.finrank p (by decide)
  have hKcard : Nat.card K = p ^ 2 := by rw [GaloisField.card p 2 (by decide)]
  obtain ⟨hT, γ, e, he⟩ := two_prime_interval_model_preserves_character (K := K) hqr hA hB
    X Z hi hj χA χB hX hZ (fun h => hKcard.symm ▸ hmarkA h)
    (fun h => hKcard.symm ▸ hmarkB h)
  let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
  let f (J : {J : {J : Subgroup (A × B) // Y ≤ J} //
      let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
      2 < saturatedMovingPlaneCount ρ L J.val}) : {J : Subgroup T // γ.comp J.subtype ≠ 1} :=
    ⟨e J.val, he J.val (hdetect J.val J.property)⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  let α := (extensionFieldUnitAction F K (K × K)).comp γ
  let M := Multiplicative (K × K) ⋊[linearActionMulAut α] T
  have hcomp := split_coprime_comparison_four_of_quadratic_marks hc hu
    (hc.coprime_dvd_right (hT.symm ▸ Y.index_dvd_card)) Y ρ L (fun g _ => hL g)
    hd hK hT (Finite.card_le_of_embedding e) γ (Nat.card_le_card_of_injective f hf) hp
  let fM : ULift.{u} M ≃* M := MulEquiv.ulift
  exact ⟨ULift.{u} M, inferInstance, (Nat.card_congr fM.toEquiv).trans hcomp.1,
    hcomp.2.trans_eq (Nat.card_congr fM.mapSubgroup.toEquiv).symm⟩

/-- The chosen factor characters detect every projection requiring the quadratic weight. -/
theorem exists_detecting_character_marks_of_invariant_plane_trivial_bottom
    {A B : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (D : Submodule (ZMod p) (V ⧸ L)) (hD : Module.finrank (ZMod p) D = 2)
    (hDi : ∀ g, ∀ v ∈ D, quotientModuleAction ρ L hL g v ∈ D)
    (hY : (restrictLinearAction (quotientModuleAction ρ L hL) D hDi).comp (X.prod Z).subtype = 1) :
    ∃ (C : Type u) (_ : CommGroup C) (_ : IsCyclic C) (χA : A →* C) (χB : B →* C),
      χA.comp X.subtype = 1 ∧ χB.comp Z.subtype = 1 ∧
      (χA ≠ 1 → q ∣ p ^ 2 - 1) ∧ (χB ≠ 1 → r ∣ p ^ 2 - 1) ∧
      ∀ J : {J : Subgroup (A × B) // X.prod Z ≤ J},
        let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
        2 < saturatedMovingPlaneCount ρ L J.val → (χA.coprod χB).comp J.val.subtype ≠ 1 := by
  let Y := X.prod Z
  let β := quotientModuleAction ρ L hL
  let σ := restrictLinearAction β D hDi
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Group.IsNilpotent A := hA.isNilpotent
  let : Group.IsNilpotent B := hB.isNilpotent
  let : IsCyclic σ.range := isCyclic_plane_action_range_of_nilpotent hc hu σ hD
  let : Finite σ.range := Finite.of_surjective σ.rangeRestrict σ.rangeRestrict_surjective
  let : CommGroup σ.range := IsCyclic.commGroup
  let χ := σ.rangeRestrict
  let χA := χ.comp (MonoidHom.inl A B)
  let χB := χ.comp (MonoidHom.inr A B)
  have hc₁ : χA.coprod χB = χ := by
    apply MonoidHom.ext
    rintro ⟨x, y⟩
    change χ (x, 1) * χ (1, y) = χ (x, y)
    rw [← map_mul]
    simp
  have hχY : (χA.coprod χB).comp Y.subtype = 1 := by
    rw [hc₁]
    apply MonoidHom.ext
    intro g
    exact Subtype.ext (DFunLike.congr_fun hY g)
  obtain ⟨hX, hZ⟩ := (product_character_trivial_iff χA χB X Z).mp hχY
  have hdiv := card_plane_action_range_dvd_prime_add_one hc hu σ hD
  have hdivK : Nat.card σ.range ∣ p ^ 2 - 1 := by
    have hh : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      have hh := Nat.sub_add_cancel (Nat.le_of_lt (Fact.out : p.Prime).one_lt)
      have hm := congrArg (fun n => n * (p + 1)) hh
      rw [Nat.add_mul, one_mul, show p * (p + 1) = p ^ 2 + p by ring] at hm
      omega
    rw [hh]
    exact hdiv.trans (dvd_mul_left _ _)
  have hdetect (J : {J : Subgroup (A × B) // Y ≤ J}) :
      let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
      2 < saturatedMovingPlaneCount ρ L J.val → (χA.coprod χB).comp J.val.subtype ≠ 1 := by
    let : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
    dsimp only
    intro hcount htriv
    rw [hc₁] at htriv
    have hD₀ : D ≠ ⊥ := by
      intro he
      rw [he, finrank_bot] at hD
      contradiction
    obtain ⟨v, hv, hv₀⟩ := D.ne_bot_iff.mp hD₀
    have hfixed (g : A × B) (hg : g ∈ J.val) : β g v = v := by
      have hh := DFunLike.congr_fun htriv (⟨g, hg⟩ : J.val)
      have hs : σ g = 1 := congrArg Subtype.val hh
      exact congrArg Subtype.val (DFunLike.congr_fun hs (⟨v, hv⟩ : D))
    have hle := saturated_moving_plane_count_le_one_of_fixed_vector_four hc hu ρ L hL hd J.val hv₀ hfixed
    omega
  exact ⟨σ.range, inferInstance, inferInstance, χA, χB, hX, hZ,
    exists_factor_mark_of_nontrivial hA χA hdivK,
    exists_factor_mark_of_nontrivial hB χB hdivK, hdetect⟩

/-- A global invariant plane supplies the required quadratic mark when
the projected bottom acts trivially on that plane. -/
theorem split_coprime_two_prime_comparison_four_of_invariant_plane_trivial_bottom
    {A B : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hp : 5 ≤ p) (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (D : Submodule (ZMod p) (V ⧸ L)) (hD : Module.finrank (ZMod p) D = 2)
    (hDi : ∀ g, ∀ v ∈ D, quotientModuleAction ρ L hL g v ∈ D)
    (hY : (restrictLinearAction (quotientModuleAction ρ L hL) D hDi).comp (X.prod Z).subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (A × B)
    let B₀ := splitCoordinateSubgroup (X.prod Z) ρ L (fun g _ => hL g)
    ∃ (M : Type u) (_ : Group M), Nat.card M = B₀.index ∧
      Nat.card {U : Subgroup E // B₀ ≤ U} ≤ Nat.card (Subgroup M) := by
  obtain ⟨C, _, _, χA, χB, hX, hZ, hq, hr, hdetect⟩ := exists_detecting_character_marks_of_invariant_plane_trivial_bottom
    hc hu hA hB X Z ρ L hL hd D hD hDi hY
  exact split_coprime_two_prime_comparison_four_of_detecting_character_marks
    hp hc hu hqr hA hB X Z hi hj ρ L hL hd χA χB hX hZ hq hr hdetect

/-- For a reducible dimension-four quotient action, a nonzero fixed space
gives the central model, and a fixed-free action gives a plane mark. -/
theorem split_coprime_two_prime_comparison_four_of_reducible_action_trivial_bottom
    {A B : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hp : 5 ≤ p) (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (D : Submodule (ZMod p) (V ⧸ L)) (hD₀ : D ≠ ⊥) (hD₁ : D ≠ ⊤)
    (hDi : ∀ g, ∀ v ∈ D, quotientModuleAction ρ L hL g v ∈ D)
    (hY : (quotientModuleAction ρ L hL).comp (X.prod Z).subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (A × B)
    let B₀ := splitCoordinateSubgroup (X.prod Z) ρ L (fun g _ => hL g)
    ∃ (M : Type u) (_ : Group M), Nat.card M = B₀.index ∧
      Nat.card {U : Subgroup E // B₀ ≤ U} ≤ Nat.card (Subgroup M) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let Y := X.prod Z
  let β := quotientModuleAction ρ L hL
  let A₀ := linear_fixed_submodule (⊤ : Subgroup (A × B)) β
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  by_cases hf : A₀ = ⊥
  · let : Fintype (⊤ : Subgroup (A × B)) := Fintype.ofFinite _
    let W := (subgroup_average (⊤ : Subgroup (A × B)) β).ker
    have hW : W = ⊤ := by
      have hh := (isCompl_fixed_averaging_kernel ⊤ β (top_card_cast_ne_zero_of_coprime hc)).sup_eq_top
      change A₀ ⊔ W = ⊤ at hh
      rwa [hf, bot_sup_eq] at hh
    have hbot : ∀ g, ∀ v ∈ (⊥ : Submodule F Q), β g v ∈ (⊥ : Submodule F Q) :=
      fun g v hv => by simpa only [Submodule.mem_bot, map_zero] using congrArg (β g) hv
    have hWinv : ∀ g, ∀ v ∈ W, β g v ∈ W := by rw [hW]; exact fun _ _ _ => Submodule.mem_top
    have hDW : D ≤ W := by rw [hW]; exact le_top
    have h₁ := finrank_invariant_moving_section_ne_one hc hu β ⊥ D bot_le hDW hbot hDi
    have h₃ := finrank_invariant_moving_section_ne_one hc hu β D W hDW le_rfl hDi hWinv
    rw [finrank_bot, Nat.sub_zero] at h₁
    rw [hW, finrank_top, hd] at h₃
    have hpos : 0 < Module.finrank F D := Nat.pos_of_ne_zero (fun hz => hD₀ (Submodule.finrank_eq_zero.mp hz))
    have hlt : Module.finrank F D < 4 :=
      lt_of_le_of_ne ((Submodule.finrank_le D).trans_eq hd)
        (fun h => hD₁ (Submodule.eq_top_of_finrank_eq (h.trans hd.symm)))
    change Module.finrank F D ≠ 1 at h₁
    change 4 - Module.finrank F D ≠ 1 at h₃
    have hD₂ : Module.finrank F D = 2 := by omega
    apply split_coprime_two_prime_comparison_four_of_invariant_plane_trivial_bottom hp hc hu hqr
      hA hB X Z hi hj ρ L hL hd D hD₂ hDi
    apply MonoidHom.ext
    intro g
    apply LinearEquiv.ext
    intro v
    exact Subtype.ext (DFunLike.congr_fun (DFunLike.congr_fun hY g) v.val)
  · obtain ⟨v, hv, hv₀⟩ := A₀.ne_bot_iff.mp hf
    let K := GaloisField p 2
    obtain ⟨hT, _, e, _⟩ := two_prime_interval_model_preserves_character (K := K) hqr hA hB
      X Z hi hj (1 : A →* Kˣ) (1 : B →* Kˣ) (MonoidHom.one_comp _) (MonoidHom.one_comp _)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim)
    let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
    let M := Multiplicative Q × T
    have hmodel := split_coprime_comparison_of_relative_dimension_ge_four hc hu Y ρ L
      (fun g _ => hL g) hd.ge (fun J _ => by
        dsimp only
        let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
        intro _
        exact Or.inr ((saturated_moving_plane_count_le_one_of_fixed_vector_four hc hu ρ L hL hd J hv₀
          (fun g _ => hv g (Subgroup.mem_top g))).trans (by decide)))
      hT.symm (Finite.card_le_of_embedding e)
    exact ⟨M, inferInstance, hmodel⟩

private theorem splitCoordinateMultiplicity_eq_one_of_zero_bottom_fixed
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (z : SplitIntervalCoordinates Y ρ L)
    (hfix : linear_fixed_submodule Y (quotientModuleAction ρ L hL) = ⊥) :
    splitCoordinateMultiplicity Y ρ L z = 1 := by
  let : Fintype Y := Fintype.ofFinite _
  let : Fintype z.val.1 := Fintype.ofFinite _
  have hr (U : Subgroup G) [Fintype U] : (Fintype.card U : ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff _ _).mp hz
    rw [← Nat.card_eq_fintype_card] at hh
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hc) (hh.trans ((Subgroup.card_dvd_of_le (show U ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd))
  let R := linear_fixed_submodule Y ρ ⊓ (subgroup_average z.val.1 ρ).ker
  have hRD : R ≤ z.val.2 := by
    intro x hx
    have hh : L.mkQ x ∈ linear_fixed_submodule Y (quotientModuleAction ρ L hL) := by
      intro g hg
      rw [quotientModuleAction_mkQ, hx.1 g hg]
    rw [hfix] at hh
    have hh' : L.mkQ x = 0 := hh
    exact z.property.2.1 (show x ∈ L by rwa [← Submodule.ker_mkQ L, LinearMap.mem_ker])
  rw [splitCoordinateMultiplicity_eq_pow Y ρ L z (hr Y) (hr z.val.1)]
  change p ^ (Module.finrank (ZMod p) R - Module.finrank (ZMod p) (z.val.2 ⊓ R : Submodule _ _)) = 1
  rw [inf_eq_right.mpr hRD, Nat.sub_self, pow_zero]

/-- An active bottom eliminates the multiplicity excess of the exceptional
four-dimensional projections, so all fibers fit the central comparison. -/
theorem split_coprime_comparison_four_of_active_bottom
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype ≠ 1)
    (hi : Y.index = Nat.card T)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  apply split_total_comparison_of_uniform_projection_bounds Y ρ L (fun g _ => hL g) hi he
  intro J
  change Nat.card {U : {U : Subgroup E // B ≤ U} // U.val.map SemidirectProduct.rightHom = J} ≤ _
  by_cases hYJ : Y ≤ J
  swap
  · have hempty : IsEmpty {U : {U : Subgroup E // B ≤ U} //
        U.val.map SemidirectProduct.rightHom = J} := ⟨fun U =>
      hYJ (U.property ▸ (splitIntervalCoordinates Y ρ L (fun g _ => hL g) U.val).property.1)⟩
    rw [Finite.card_eq_zero_iff.mpr hempty]
    exact Nat.zero_le _
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  have hM : L = M := le_antisymm (le_invariantSpan _ _)
    (invariantSpan_le _ le_rfl (fun g => hL g.val))
  let e := L.quotEquivOfEq M hM
  have hdM : Module.finrank F (V ⧸ M) = 4 := e.finrank_eq.symm.trans hd
  have hn : Module.finrank F W ≤ 4 := (Submodule.finrank_le W).trans_eq hdM
  by_cases hsmall : Module.finrank F W ≤ 3
  · exact split_coprime_projection_fiber_le_of_small_moving_space hc hu Y J ρ L (fun g _ => hL g) hd.ge hsmall
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hcJ := hc.coprime_dvd_right hdiv
  have huJ := hu.coprime_dvd_left hdiv
  have hw : Module.finrank F W = 4 := by omega
  by_cases hcount : saturatedMovingPlaneCount ρ L J ≤ 2
  · exact split_coprime_projection_fiber_le_of_middle_moving_rank hc Y J huJ ρ L (fun g _ => hL g)
      hd.ge (show 4 ≤ Module.finrank F W ∧ Module.finrank F W ≤ 6 by omega)
      (fun _ => Or.inr hcount)
  have hiso := exists_equivariant_complementary_planes_of_two_lt_card hcJ huJ τ hw (Nat.lt_of_not_ge hcount)
  have hcomm (g : J) (v : Q) : e (β g.val v) = τ g (e v) := by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective v
    rfl
  obtain ⟨g, hg⟩ : ∃ g : Y, β g.val ≠ 1 := by
    by_contra! h
    exact hY (MonoidHom.ext h)
  let j : J := ⟨g.val, hYJ g.property⟩
  have hj : τ j ≠ 1 := by
    intro h
    apply hg
    apply LinearEquiv.ext
    intro v
    apply e.injective
    rw [hcomm j v, h]
    rfl
  have hτfix := fixed_submodule_eq_bot_of_active_isomorphic_moving_planes hcJ huJ τ hdM hiso
    (Y.subgroupOf J) ⟨j, g.property, hj⟩
  have hfix : linear_fixed_submodule Y β = ⊥ := by
    apply bot_unique
    intro v hv
    have ht : e v ∈ linear_fixed_submodule (Y.subgroupOf J) τ := fun k hk =>
      (hcomm k v).symm.trans (congrArg e (hv k.val hk))
    rw [hτfix] at ht
    have hz : e v = 0 := ht
    exact e.injective (hz.trans (map_zero e).symm)
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L (fun g _ => hL g)
    (coprime_relative_index_cast_ne_zero hc Y) J]
  exact split_projection_coordinate_sum_le_of_unit_multiplicity Y ρ L J
    (fun z => splitCoordinateMultiplicity_eq_one_of_zero_bottom_fixed hc Y ρ L hL z.val hfix)

/-- A reducible dimension-four quotient action admits a comparison over
two coprime prime-power factors with arbitrary projected bottom action. -/
theorem split_coprime_two_prime_comparison_four_of_reducible_action
    {A B : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hp : 5 ≤ p) (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (D : Submodule (ZMod p) (V ⧸ L)) (hD₀ : D ≠ ⊥) (hD₁ : D ≠ ⊤)
    (hDi : ∀ g, ∀ v ∈ D, quotientModuleAction ρ L hL g v ∈ D) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (A × B)
    let B₀ := splitCoordinateSubgroup (X.prod Z) ρ L (fun g _ => hL g)
    ∃ (M : Type u) (_ : Group M), Nat.card M = B₀.index ∧
      Nat.card {U : Subgroup E // B₀ ≤ U} ≤ Nat.card (Subgroup M) := by
  let Q := V ⧸ L
  let K := GaloisField p 2
  let Y := X.prod Z
  by_cases hY : (quotientModuleAction ρ L hL).comp Y.subtype = 1
  · exact split_coprime_two_prime_comparison_four_of_reducible_action_trivial_bottom hp hc hu
      hqr hA hB X Z hi hj ρ L hL hd D hD₀ hD₁ hDi hY
  obtain ⟨hT, _, e, _⟩ := two_prime_interval_model_preserves_character (K := K) hqr hA hB
    X Z hi hj (1 : A →* Kˣ) (1 : B →* Kˣ) (MonoidHom.one_comp _) (MonoidHom.one_comp _)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
  let M := Multiplicative Q × T
  have hmodel := split_coprime_comparison_four_of_active_bottom hc hu Y ρ L hL hd hY
    hT.symm (Finite.card_le_of_embedding e)
  exact ⟨M, inferInstance, hmodel⟩

/-- Lift the reducible four-dimensional comparison from the projected
product to the original interval, including nonsplit extensions. -/
theorem coprime_two_prime_projected_comparison_four_of_reducible_action
    {G E V A B : Type} [Group G] [Finite G] [Group E] [Finite E]
    [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (H : Subgroup E)
    (P : Subgroup G) (hp : 5 ≤ p) (hc : p.Coprime (Nat.card P)) (hu : (Nat.card P).Coprime (p - 1))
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
      Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hD :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (H.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
      ∃ D : Submodule (ZMod p) (V ⧸ L), D ≠ ⊥ ∧ D ≠ ⊤ ∧
        ∀ g, ∀ v ∈ D, quotientModuleAction ρ L hL g v ∈ D) :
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
  obtain ⟨D, hD₀, hD₁, hDi⟩ := hD
  have hD' (g : A × B) (v : V ⧸ L) (hv : v ∈ D) :
      quotientModuleAction ρ' L (fun k => hL (f k)) g v ∈ D := by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective v
    exact hDi (f g) (L.mkQ x) hv
  have hm := split_coprime_two_prime_comparison_four_of_reducible_action
    hp hc' hu' hqr hA hB X Z hi hj ρ' L (fun k => hL (f k)) hd D hD₀ hD₁ hD'
  have hC : ∃ (M : Type) (_ : Group M), Nat.card M = C₀.index ∧
      Nat.card {J : Subgroup A' // C₀ ≤ J} ≤ Nat.card (Subgroup M) := by
    rw [he]
    exact hm
  obtain ⟨M, _, hcard, hcount⟩ :=
    lift_split_comparison_of_transitive_projection Y ρ L (fun g _ => hL g) f e.symm.injective
      (fun g => ⟨e g, 1, Y.one_mem, (mul_one _).trans (e.symm_apply_apply g)⟩) hC
  obtain ⟨_, hindex, i, _⟩ := coprime_restricted_linear_interval S H P hc ht
  exact ⟨M, inferInstance, hcard.trans hindex, (Finite.card_le_of_embedding i).trans hcount⟩

/-- If a projection needs the exceptional quadratic weight, its action
image on the coefficient quotient has order dividing p+1. -/
theorem card_projection_image_dvd_prime_add_one_of_quadratic_mark
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (J : Subgroup G) [Fintype (⊤ : Subgroup J)]
    (hm : 2 < saturatedMovingPlaneCount ρ L J) :
    Nat.card ((quotientModuleAction ρ L hL).comp J.subtype).range ∣ p + 1 := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let θ := (quotientModuleAction ρ L hL).comp J.subtype
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hM : L = M := le_antisymm (le_invariantSpan _ _)
    (invariantSpan_le _ le_rfl (fun g => hL g.val))
  let e := L.quotEquivOfEq M hM
  have hdM : Module.finrank F (V ⧸ M) = 4 := e.finrank_eq.symm.trans hd
  have hn : Module.finrank F W ≤ 4 := (Submodule.finrank_le W).trans_eq hdM
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hcJ := hc.coprime_dvd_right hdiv
  have huJ := hu.coprime_dvd_left hdiv
  have hw : Module.finrank F W = 4 := by
    by_contra hn'
    have hsmall : Module.finrank F W ≤ 3 := by omega
    let I := {D : Submodule F (V ⧸ M) // D ≤ W ∧ Module.finrank F D = 2 ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}
    have he (D : I) : D.val = W := by
      rcases small_moving_invariant_submodule_eq_bot_or_top hcJ huJ τ hsmall D.val
        D.property.1 D.property.2.2 with he | he
      · have hz := D.property.2.1
        rw [he, finrank_bot] at hz
        contradiction
      · exact he
    have hh : Nat.card I ≤ 1 := by
      simpa using Nat.card_le_card_of_injective (fun _ : I => ()) (fun D E _ =>
        Subtype.ext ((he D).trans (he E).symm))
    change 2 < Nat.card I at hm
    omega
  have hiso := exists_equivariant_complementary_planes_of_two_lt_card hcJ huJ τ hw hm
  obtain ⟨D, σ, _, hD, _, hker⟩ := exists_diagonal_plane_action_of_isomorphic_moving_planes τ hdM hiso
  have hcomm (g : J) (v : V ⧸ L) : e (θ g v) = τ g (e v) := by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective v
    rfl
  have hker' : θ.ker = τ.ker := by
    ext g
    simp only [MonoidHom.mem_ker]
    constructor
    · intro hg
      apply LinearEquiv.ext
      intro v
      obtain ⟨w, rfl⟩ := e.surjective v
      rw [← hcomm, hg]
      rfl
    · intro hg
      apply LinearEquiv.ext
      intro v
      apply e.injective
      rw [hcomm, hg]
      rfl
  let equiv := (QuotientGroup.quotientKerEquivRange θ).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (hker'.trans hker)).trans (QuotientGroup.quotientKerEquivRange σ))
  change Nat.card θ.range ∣ p + 1
  rw [Nat.card_congr equiv.toEquiv]
  exact card_plane_action_range_dvd_prime_add_one hcJ huJ σ hD

/-- The chosen factor characters detect every projection requiring the quadratic weight. -/
theorem exists_detecting_character_marks_of_cyclic_image_trivial_bottom
    {A B : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hco : X.index.Coprime Z.index)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    [IsCyclic (quotientModuleAction ρ L hL).range]
    (hY : (quotientModuleAction ρ L hL).comp (X.prod Z).subtype = 1) :
    ∃ (C : Type u) (_ : CommGroup C) (_ : IsCyclic C) (χA : A →* C) (χB : B →* C),
      χA.comp X.subtype = 1 ∧ χB.comp Z.subtype = 1 ∧
      (χA ≠ 1 → q ∣ p ^ 2 - 1) ∧ (χB ≠ 1 → r ∣ p ^ 2 - 1) ∧
      ∀ J : {J : Subgroup (A × B) // X.prod Z ≤ J},
        let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
        2 < saturatedMovingPlaneCount ρ L J.val → (χA.coprod χB).comp J.val.subtype ≠ 1 := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let Y := X.prod Z
  let β := quotientModuleAction ρ L hL
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : CommGroup β.range := IsCyclic.commGroup
  let χ := β.rangeRestrict
  let χA := if q ∣ p + 1 then χ.comp (MonoidHom.inl A B) else 1
  let χB := if r ∣ p + 1 then χ.comp (MonoidHom.inr A B) else 1
  have hX : χA.comp X.subtype = 1 := by
    by_cases h : q ∣ p + 1
    · simp only [χA, if_pos h]
      apply MonoidHom.ext
      intro x
      exact Subtype.ext (DFunLike.congr_fun hY (⟨(x.val, 1), ⟨x.property, Z.one_mem⟩⟩ : Y))
    · simp [χA, h]
  have hZ : χB.comp Z.subtype = 1 := by
    by_cases h : r ∣ p + 1
    · simp only [χB, if_pos h]
      apply MonoidHom.ext
      intro z
      exact Subtype.ext (DFunLike.congr_fun hY (⟨(1, z.val), ⟨X.one_mem, z.property⟩⟩ : Y))
    · simp [χB, h]
  have hp₂ : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    have hm := congrArg (fun n => n * (p + 1)) (Nat.sub_add_cancel (Nat.le_of_lt (Fact.out : p.Prime).one_lt))
    rw [Nat.add_mul, one_mul, show p * (p + 1) = p ^ 2 + p by ring] at hm
    omega
  have hmarkA (h : χA ≠ 1) : q ∣ p ^ 2 - 1 := by
    have hq : q ∣ p + 1 := by by_contra hq; exact h (if_neg hq)
    rw [hp₂]
    exact hq.trans (dvd_mul_left _ _)
  have hmarkB (h : χB ≠ 1) : r ∣ p ^ 2 - 1 := by
    have hr : r ∣ p + 1 := by by_contra hr; exact h (if_neg hr)
    rw [hp₂]
    exact hr.trans (dvd_mul_left _ _)
  refine ⟨β.range, inferInstance, inferInstance, χA, χB, hX, hZ, hmarkA, hmarkB, ?_⟩
  intro J
  dsimp only
  let : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
  intro hm htriv
  let θ := β.comp J.val.subtype
  have hcard : Nat.card θ.range ∣ p + 1 :=
    card_projection_image_dvd_prime_add_one_of_quadratic_mark hc hu ρ L hL hd J.val hm
  have horder (x : J.val) : orderOf (β x.val) ∣ p + 1 := by
    let y : θ.range := θ.rangeRestrict x
    exact (orderOf_map_dvd θ.range.subtype y).trans ((orderOf_dvd_natCard y).trans hcard)
  obtain ⟨U, W, hU, hW, hJ⟩ := coprime_product_overgroup X Z hco J.property
  have htriv' := htriv
  rw [hJ] at htriv'
  obtain ⟨hU₁, hW₁⟩ := (product_character_trivial_iff χA χB U W).mp htriv'
  have hu₁ (x : A) (hx : x ∈ U) : β (x, 1) = 1 := by
    by_cases hq : q ∣ p + 1
    · have h := DFunLike.congr_fun hU₁ (⟨x, hx⟩ : U)
      rw [show χA = χ.comp (MonoidHom.inl A B) from if_pos hq] at h
      exact congrArg Subtype.val h
    · have h := horder ⟨(x, 1), hJ.symm ▸ (show (x, 1) ∈ U.prod W from ⟨hx, W.one_mem⟩)⟩
      have h₁ := orderOf_map_dvd (β.comp (MonoidHom.inl A B)) x
      have h₂ := hA.orderOf_coprime ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr hq) x
      exact orderOf_eq_one_iff.mp
        (Nat.dvd_one.mp (h₂.gcd_eq_one ▸ Nat.dvd_gcd h₁ h))
  have hw₁ (x : B) (hx : x ∈ W) : β (1, x) = 1 := by
    by_cases hr : r ∣ p + 1
    · have h := DFunLike.congr_fun hW₁ (⟨x, hx⟩ : W)
      rw [show χB = χ.comp (MonoidHom.inr A B) from if_pos hr] at h
      exact congrArg Subtype.val h
    · have h := horder ⟨(1, x), hJ.symm ▸ (show (1, x) ∈ U.prod W from ⟨U.one_mem, hx⟩)⟩
      have h₁ := orderOf_map_dvd (β.comp (MonoidHom.inr A B)) x
      have h₂ := hB.orderOf_coprime ((Fact.out : r.Prime).coprime_iff_not_dvd.mpr hr) x
      exact orderOf_eq_one_iff.mp
        (Nat.dvd_one.mp (h₂.gcd_eq_one ▸ Nat.dvd_gcd h₁ h))
  let : Nontrivial Q := nontrivial_of_finrank_pos (R := F) (hd.symm ▸ (by decide : 0 < 4))
  obtain ⟨v, hv⟩ := exists_ne (0 : Q)
  have hfixed (g : A × B) (hg : g ∈ J.val) : β g v = v := by
    have hg' : g ∈ U.prod W := hJ ▸ hg
    have he : g = (g.1, 1) * (1, g.2) := by simp
    rw [he, map_mul, hu₁ g.1 hg'.1, hw₁ g.2 hg'.2]
    rfl
  have hle := saturated_moving_plane_count_le_one_of_fixed_vector_four hc hu ρ L hL hd J.val hv hfixed
  omega

/-- If the quotient action has cyclic image, the factors whose primes divide
p+1 detect every exceptional projection and supply the quadratic model. -/
theorem split_coprime_two_prime_comparison_four_of_cyclic_image_trivial_bottom
    {A B : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hp : 5 ≤ p) (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    [IsCyclic (quotientModuleAction ρ L hL).range]
    (hY : (quotientModuleAction ρ L hL).comp (X.prod Z).subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (A × B)
    let B₀ := splitCoordinateSubgroup (X.prod Z) ρ L (fun g _ => hL g)
    ∃ (M : Type u) (_ : Group M), Nat.card M = B₀.index ∧
      Nat.card {U : Subgroup E // B₀ ≤ U} ≤ Nat.card (Subgroup M) := by
  obtain ⟨C, _, _, χA, χB, hX, hZ, hq, hr, hdetect⟩ := exists_detecting_character_marks_of_cyclic_image_trivial_bottom
    hc hu hA hB X Z (by rw [hi, hj]; exact hqr.pow _ _) ρ L hL hd hY
  exact split_coprime_two_prime_comparison_four_of_detecting_character_marks
    hp hc hu hqr hA hB X Z hi hj ρ L hL hd χA χB hX hZ hq hr hdetect

end LeftToSolve.MO242299
