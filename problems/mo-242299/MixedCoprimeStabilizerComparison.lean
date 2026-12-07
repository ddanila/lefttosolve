import MixedCoprimeIrreducibleAction

open Module

namespace LeftToSolve.MO242299

universe u

/-- More than two invariant planes force full moving rank in relative
dimension four. In particular the projection stabilizes the bottom. -/
theorem full_saturated_moving_rank_four_of_quadratic_mark
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (J : Subgroup G) [Fintype (⊤ : Subgroup J)]
    (hm : 2 < saturatedMovingPlaneCount ρ L J) :
    Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker = 4 := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hsurj := LinearMap.finrank_le_finrank_of_surjective (f := L.mapQ M LinearMap.id (le_invariantSpan _ _))
    (fun x => by obtain ⟨v, rfl⟩ := M.mkQ_surjective x; exact ⟨L.mkQ v, rfl⟩)
  have hn : Module.finrank F W ≤ 4 := ((Submodule.finrank_le W).trans hsurj).trans_eq hd
  change Module.finrank F W = 4
  by_contra hn'
  have hsmall : Module.finrank F W ≤ 3 := by omega
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  let I := {D : Submodule F (V ⧸ M) // D ≤ W ∧ Module.finrank F D = 2 ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}
  have he (D : I) : D.val = W := by
    rcases small_moving_invariant_submodule_eq_bot_or_top (hc.coprime_dvd_right hdiv)
      (hu.coprime_dvd_left hdiv) τ hsmall D.val D.property.1 D.property.2.2 with he | he
    · have hrank := D.property.2.1
      rw [he, finrank_bot] at hrank
      contradiction
    · exact he
  have hh : Nat.card I ≤ 1 := by
    simpa using Nat.card_le_card_of_injective (fun _ : I => ()) (fun D E _ =>
      Subtype.ext ((he D).trans (he E).symm))
  change 2 < Nat.card I at hm
  omega

/-- Every exceptional dimension-four projection lies in the stabilizer
of the original bottom subspace. -/
theorem quadratic_mark_le_bottom_stabilizer
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (J : Subgroup G) [Fintype (⊤ : Subgroup J)]
    (hm : 2 < saturatedMovingPlaneCount ρ L J) :
    J ≤ linearSubspaceStabilizer ρ L := by
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hw := full_saturated_moving_rank_four_of_quadratic_mark hc hu ρ L hd J hm
  have he := (full_saturated_moving_rank_forces_invariant_bottom J
    (hc.coprime_dvd_right hdiv) ρ L (hw.trans hd.symm)).1
  intro g hg
  have hi := invariantSpan_invariant (ρ.comp J.subtype) L
  rw [he] at hi
  exact ⟨hi ⟨g, hg⟩, hi ⟨g⁻¹, J.inv_mem hg⟩⟩

/-- Pulling a marked model character back along a surjection preserves active
counts by taking preimages of active projection subgroups. -/
theorem active_projection_card_le_of_surjective {A B C : Type*}
    [Group A] [Finite A] [Group B] [Finite B] [Group C] (f : A →* B) (hf : Function.Surjective f) (χ : B →* C) :
    Nat.card {J : Subgroup B // χ.comp J.subtype ≠ 1} ≤
      Nat.card {J : Subgroup A // (χ.comp f).comp J.subtype ≠ 1} := by
  let g (J : {J : Subgroup B // χ.comp J.subtype ≠ 1}) :
      {J : Subgroup A // (χ.comp f).comp J.subtype ≠ 1} :=
    ⟨J.val.comap f, fun h => J.property (MonoidHom.ext fun x => by
      obtain ⟨y, hy⟩ := hf x.val
      have hyJ : y ∈ J.val.comap f := by change f y ∈ J.val; rw [hy]; exact x.property
      have hh := DFunLike.congr_fun h (⟨y, hyJ⟩ : J.val.comap f)
      change χ (f y) = 1 at hh
      change χ x.val = 1
      rwa [hy] at hh)⟩
  exact Nat.card_le_card_of_injective g (fun _ _ h =>
    Subtype.ext (Subgroup.comap_injective hf (congrArg Subtype.val h)))

/-- Restricting the coordinate sets gives a surjection onto the elementary
model of any shorter pair of factor indices. -/
theorem exists_surjective_elementary_product_of_le {q r a b c d : ℕ} [Fact q.Prime] [Fact r.Prime]
    (ha : c ≤ a) (hb : d ≤ b) :
    let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
    let T₀ := Multiplicative (Fin c → ZMod q) × Multiplicative (Fin d → ZMod r)
    ∃ f : T →* T₀, Function.Surjective f := by
  let f := LinearMap.funLeft (ZMod q) (ZMod q) (Fin.castLEEmb ha)
  let g := LinearMap.funLeft (ZMod r) (ZMod r) (Fin.castLEEmb hb)
  have hf := LinearMap.funLeft_surjective_of_injective (ZMod q) (ZMod q)
    (Fin.castLEEmb ha) (Fin.castLEEmb ha).injective
  have hg := LinearMap.funLeft_surjective_of_injective (ZMod r) (ZMod r)
    (Fin.castLEEmb hb) (Fin.castLEEmb hb).injective
  exact ⟨f.toAddMonoidHom.toMultiplicative.prodMap g.toAddMonoidHom.toMultiplicative,
    hf.prodMap hg⟩

/-- A marked projection stays marked when computed inside a group acting
on the same bottom quotient and surjecting onto that projection. -/
theorem quadratic_mark_of_projected_subgroup_map
    {G G₀ V : Type*} [Group G] [Finite G] [Group G₀] [Finite G₀] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (hc₀ : p.Coprime (Nat.card G₀))
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (f : G₀ →* G)
    (hL : ∀ g, ∀ v ∈ L, ρ (f g) v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (J : Subgroup G₀) [Fintype (⊤ : Subgroup J)] [Fintype (⊤ : Subgroup (J.map f))]
    (hm : 2 < saturatedMovingPlaneCount ρ L (J.map f)) :
    2 < saturatedMovingPlaneCount (ρ.comp f) L J := by
  let F := ZMod p
  let U := J.map f
  let q := f.subgroupMap J
  let M := invariantSpan (ρ.comp U.subtype) L
  let M₀ := invariantSpan ((ρ.comp f).comp J.subtype) L
  let τ := saturatedProjectionAction ρ L U
  let τ₀ := saturatedProjectionAction (ρ.comp f) L J
  let W := (subgroup_average (⊤ : Subgroup U) τ).ker
  let W₀ := (subgroup_average (⊤ : Subgroup J) τ₀).ker
  let A := linear_fixed_submodule (⊤ : Subgroup U) τ
  let A₀ := linear_fixed_submodule (⊤ : Subgroup J) τ₀
  let I := {D : Submodule F (V ⧸ M) // D ≤ W ∧ Module.finrank F D = 2 ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}
  let I₀ := {D : Submodule F (V ⧸ M₀) // D ≤ W₀ ∧ Module.finrank F D = 2 ∧ ∀ g, ∀ v ∈ D, τ₀ g v ∈ D}
  change 2 < Nat.card I₀
  change 2 < Nat.card I at hm
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ M₀) := Finite.of_surjective M₀.mkQ M₀.mkQ_surjective
  have hcU := hc.coprime_dvd_right
    ((Subgroup.card_dvd_of_le (show U ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd)
  have hcJ := hc₀.coprime_dvd_right
    ((Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G₀)).dvd)
  have hw := full_saturated_moving_rank_four_of_quadratic_mark hc hu ρ L hd U hm
  obtain ⟨hM, hA⟩ := full_saturated_moving_rank_forces_invariant_bottom U hcU ρ L (hw.trans hd.symm)
  have hM₀ : M₀ = L := le_antisymm (invariantSpan_le _ le_rfl (fun g => hL g.val)) (le_invariantSpan _ _)
  let e := M.quotEquivOfEq M₀ (hM.trans hM₀.symm)
  have he (g : J) (v : V ⧸ M) : e (τ (q g) v) = τ₀ g (e v) := by
    obtain ⟨x, rfl⟩ := M.mkQ_surjective v
    rfl
  have hA₀ : A₀ = ⊥ := by
    apply bot_unique
    intro x hx
    obtain ⟨v, rfl⟩ := e.surjective x
    have hv : v ∈ A := by
      intro g _
      obtain ⟨k, rfl⟩ := f.subgroupMap_surjective J g
      apply e.injective
      rw [he]
      exact hx k (Subgroup.mem_top k)
    change A = ⊥ at hA
    rw [hA] at hv
    have hz : v = 0 := hv
    rw [hz, map_zero]
    exact Submodule.zero_mem _
  have hW₀ : W₀ = ⊤ := by
    have hh := (isCompl_fixed_averaging_kernel (⊤ : Subgroup J) τ₀
      (top_card_cast_ne_zero_of_coprime hcJ)).sup_eq_top
    change A₀ ⊔ W₀ = ⊤ at hh
    rwa [hA₀, bot_sup_eq] at hh
  let i (D : I) : I₀ :=
    ⟨D.val.map e.toLinearMap, by rw [hW₀]; exact le_top, by rw [LinearEquiv.finrank_map_eq, D.property.2.1],
      fun g v hv => by
        obtain ⟨w, hw, rfl⟩ := hv
        exact ⟨τ (q g) w, D.property.2.2 (q g) w hw, he g w⟩⟩
  have hi : Function.Injective i := fun D E h =>
    Subtype.ext (Submodule.map_injective_of_injective e.injective (congrArg Subtype.val h))
  exact hm.trans_le (Nat.card_le_card_of_injective i hi)

/-- For an invariant dimension-four quotient with a trivial projected bottom
action, the elementary product has a character activating at least as many
subgroups as the number of source projections that need the quadratic weight. -/
theorem exists_covering_quadratic_character_of_invariant_trivial_bottom
    {A B : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hp : 5 ≤ p) (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hY : (quotientModuleAction ρ L hL).comp (X.prod Z).subtype = 1) :
    let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
    ∃ γ : T →* (GaloisField p 2)ˣ,
      Nat.card {J : {J : Subgroup (A × B) // X.prod Z ≤ J} //
        let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
        2 < saturatedMovingPlaneCount ρ L J.val} ≤
      Nat.card {J : Subgroup T // γ.comp J.subtype ≠ 1} := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let Y := X.prod Z
  let K := GaloisField p 2
  let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
  let A₀ := linear_fixed_submodule (⊤ : Subgroup (A × B)) β
  let I := {J : {J : Subgroup (A × B) // Y ≤ J} //
    let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
    2 < saturatedMovingPlaneCount ρ L J.val}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Nontrivial Q := nontrivial_of_finrank_pos (R := F) (hd.symm ▸ (by decide : 0 < 4))
  let : Group.IsNilpotent A := hA.isNilpotent
  let : Group.IsNilpotent B := hB.isNilpotent
  have hcidx : X.index.Coprime Z.index := by
    rw [hi, hj]
    exact hqr.pow _ _
  have make {C : Type u} [CommGroup C] [IsCyclic C] (χA : A →* C) (χB : B →* C)
      (hX : χA.comp X.subtype = 1) (hZ : χB.comp Z.subtype = 1)
      (hq : χA ≠ 1 → q ∣ p ^ 2 - 1) (hr : χB ≠ 1 → r ∣ p ^ 2 - 1)
      (hdetect : ∀ J : {J : Subgroup (A × B) // Y ≤ J},
        let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
        2 < saturatedMovingPlaneCount ρ L J.val → (χA.coprod χB).comp J.val.subtype ≠ 1) :
      ∃ γ : T →* Kˣ, Nat.card I ≤ Nat.card {J : Subgroup T // γ.comp J.subtype ≠ 1} := by
    have hK : Nat.card K = p ^ 2 := by rw [GaloisField.card p 2 (by decide)]
    obtain ⟨_, γ, e, he⟩ := two_prime_interval_model_preserves_character (K := K) hqr hA hB
      X Z hi hj χA χB hX hZ (fun h => hK.symm ▸ hq h) (fun h => hK.symm ▸ hr h)
    let f (J : I) : {J : Subgroup T // γ.comp J.subtype ≠ 1} :=
      ⟨e J.val, he J.val (hdetect J.val J.property)⟩
    exact ⟨γ, Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))⟩
  change ∃ γ : T →* Kˣ, Nat.card I ≤ Nat.card {J : Subgroup T // γ.comp J.subtype ≠ 1}
  by_cases hf : A₀ = ⊥
  swap
  · obtain ⟨v, hv, hv₀⟩ := A₀.ne_bot_iff.mp hf
    let hI : IsEmpty I := ⟨fun J => by
      let : Fintype (⊤ : Subgroup J.val.val) := Fintype.ofFinite _
      have h := saturated_moving_plane_count_le_one_of_fixed_vector_four hc hu ρ L hL hd
        J.val.val hv₀ (fun g _ => hv g (Subgroup.mem_top g))
      exact (not_lt_of_ge (h.trans (by decide : 1 ≤ 2))) J.property⟩
    exact ⟨1, (Finite.card_eq_zero_iff.mpr hI).symm ▸ Nat.zero_le _⟩
  by_cases hirr : ∀ D : Submodule F Q, (∀ g, ∀ v ∈ D, β g v ∈ D) → D = ⊥ ∨ D = ⊤
  · have hpodd := (Fact.out : p.Prime).eq_two_or_odd
    have h₂ : 2 ∣ p - 1 := by omega
    have hcop : (Nat.card (A × B)).Coprime (Module.finrank F Q) := by
      rw [hd, show 4 = 2 ^ 2 by decide]
      exact (hu.coprime_dvd_right h₂).pow_right _
    let : IsCyclic β.range := isCyclic_range_of_irreducible_nilpotent_action_of_coprime_finrank β hcop hirr
    obtain ⟨C, _, _, χA, χB, hX, hZ, hq, hr, hdetect⟩ :=
      exists_detecting_character_marks_of_cyclic_image_trivial_bottom hc hu hA hB X Z hcidx ρ L hL hd hY
    exact make χA χB hX hZ hq hr hdetect
  push Not at hirr
  obtain ⟨D, hDi, hD₀, hD₁⟩ := hirr
  let : Fintype (⊤ : Subgroup (A × B)) := Fintype.ofFinite _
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
  have hY' : (restrictLinearAction β D hDi).comp Y.subtype = 1 := by
    apply MonoidHom.ext
    intro g
    apply LinearEquiv.ext
    intro v
    exact Subtype.ext (DFunLike.congr_fun (DFunLike.congr_fun hY g) v.val)
  obtain ⟨C, _, _, χA, χB, hX, hZ, hq, hr, hdetect⟩ :=
    exists_detecting_character_marks_of_invariant_plane_trivial_bottom hc hu hA hB X Z
      ρ L hL hd D hD₂ hDi hY'
  exact make χA χB hX hZ hq hr hdetect

private theorem splitCoordinateMultiplicity_eq_one_of_zero_projected_bottom_fixed
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) (z : SplitIntervalCoordinates Y ρ L)
    (hfix : linear_fixed_submodule ⊤ (quotientModuleAction (ρ.comp Y.subtype) L (fun g => hL g.val g.property)) = ⊥) :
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
    have hh : L.mkQ x ∈ linear_fixed_submodule ⊤ (quotientModuleAction (ρ.comp Y.subtype) L (fun g => hL g.val g.property)) := by
      intro g hg
      calc
        _ = L.mkQ ((ρ.comp Y.subtype) g x) := quotientModuleAction_mkQ _ _ _ _ _
        _ = _ := congrArg L.mkQ (hx.1 g.val g.property)
    rw [hfix] at hh
    have hh' : L.mkQ x = 0 := hh
    exact z.property.2.1 (show x ∈ L by rwa [← Submodule.ker_mkQ L, LinearMap.mem_ker])
  rw [splitCoordinateMultiplicity_eq_pow Y ρ L z (hr Y) (hr z.val.1)]
  change p ^ (Module.finrank (ZMod p) R - Module.finrank (ZMod p) (z.val.2 ⊓ R : Submodule _ _)) = 1
  rw [inf_eq_right.mpr hRD, Nat.sub_self, pow_zero]

/-- An active bottom eliminates the multiplicity excess of the exceptional
four-dimensional projections, so all fibers fit the central comparison. -/
theorem split_coprime_comparison_four_of_active_projected_bottom
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hY : quotientModuleAction (ρ.comp Y.subtype) L (fun g => hL g.val g.property) ≠ 1)
    (hi : Y.index = Nat.card T)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction (ρ.comp Y.subtype) L (fun g => hL g.val g.property)
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  apply split_total_comparison_of_uniform_projection_bounds Y ρ L hL hi he
  intro J
  change Nat.card {U : {U : Subgroup E // B ≤ U} // U.val.map SemidirectProduct.rightHom = J} ≤ _
  by_cases hYJ : Y ≤ J
  swap
  · have hempty : IsEmpty {U : {U : Subgroup E // B ≤ U} //
        U.val.map SemidirectProduct.rightHom = J} := ⟨fun U =>
      hYJ (U.property ▸ (splitIntervalCoordinates Y ρ L hL U.val).property.1)⟩
    rw [Finite.card_eq_zero_iff.mpr hempty]
    exact Nat.zero_le _
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  have hsurj := LinearMap.finrank_le_finrank_of_surjective (f := L.mapQ M LinearMap.id (le_invariantSpan _ _))
    (fun x => by obtain ⟨v, rfl⟩ := M.mkQ_surjective x; exact ⟨L.mkQ v, rfl⟩)
  have hn : Module.finrank F W ≤ 4 := ((Submodule.finrank_le W).trans hsurj).trans_eq hd
  by_cases hsmall : Module.finrank F W ≤ 3
  · exact split_coprime_projection_fiber_le_of_small_moving_space hc hu Y J ρ L hL hd.ge hsmall
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hcJ := hc.coprime_dvd_right hdiv
  have huJ := hu.coprime_dvd_left hdiv
  have hw : Module.finrank F W = 4 := by omega
  by_cases hcount : saturatedMovingPlaneCount ρ L J ≤ 2
  · exact split_coprime_projection_fiber_le_of_middle_moving_rank hc Y J huJ ρ L hL
      hd.ge (show 4 ≤ Module.finrank F W ∧ Module.finrank F W ≤ 6 by omega)
      (fun _ => Or.inr hcount)
  have hiso := exists_equivariant_complementary_planes_of_two_lt_card hcJ huJ τ hw (Nat.lt_of_not_ge hcount)
  have hM := (full_saturated_moving_rank_forces_invariant_bottom J hcJ ρ L (hw.trans hd.symm)).1
  let e := L.quotEquivOfEq M hM.symm
  have hdM : Module.finrank F (V ⧸ M) = 4 := e.finrank_eq.symm.trans hd
  let j (g : Y) : J := ⟨g.val, hYJ g.property⟩
  have hcomm (g : Y) (v : Q) : e (β g v) = τ (j g) (e v) := by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective v
    rfl
  obtain ⟨g, hg⟩ : ∃ g : Y, β g ≠ 1 := by
    by_contra! h
    exact hY (MonoidHom.ext h)
  have hj : τ (j g) ≠ 1 := by
    intro h
    apply hg
    apply LinearEquiv.ext
    intro v
    apply e.injective
    rw [hcomm g v, h]
    rfl
  have hτfix := fixed_submodule_eq_bot_of_active_isomorphic_moving_planes hcJ huJ τ hdM hiso
    (Y.subgroupOf J) ⟨j g, g.property, hj⟩
  have hfix : linear_fixed_submodule ⊤ β = ⊥ := by
    apply bot_unique
    intro v hv
    have ht : e v ∈ linear_fixed_submodule (Y.subgroupOf J) τ := fun k hk =>
      (hcomm ⟨k.val, hk⟩ v).symm.trans (congrArg e (hv ⟨k.val, hk⟩ (Subgroup.mem_top _)))
    rw [hτfix] at ht
    have hz : e v = 0 := ht
    exact e.injective (hz.trans (map_zero e).symm)
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L hL
    (coprime_relative_index_cast_ne_zero hc Y) J]
  exact split_projection_coordinate_sum_le_of_unit_multiplicity Y ρ L J
    (fun z => splitCoordinateMultiplicity_eq_one_of_zero_projected_bottom_fixed hc Y ρ L hL z.val hfix)

/-- For a trivial projected bottom action, count exceptional projections
inside the stabilizer and pull its character back to an elementary model
of the full relative index. -/
theorem split_coprime_two_prime_comparison_four_of_trivial_projected_bottom
    {A B : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hp : 5 ≤ p) (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ X.prod Z, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hY : quotientModuleAction (ρ.comp (X.prod Z).subtype) L (fun g => hL g.val g.property) = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (A × B)
    let B₀ := splitCoordinateSubgroup (X.prod Z) ρ L hL
    ∃ (M : Type u) (_ : Group M), Nat.card M = B₀.index ∧
      Nat.card {U : Subgroup E // B₀ ≤ U} ≤ Nat.card (Subgroup M) := by
  classical
  let F := ZMod p
  let K := GaloisField p 2
  let Y := X.prod Z
  let S := linearSubspaceStabilizer ρ L
  let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
  have hcidx : X.index.Coprime Z.index := by
    rw [hi, hj]
    exact hqr.pow _ _
  have hYS : Y ≤ S := fun g hg => ⟨hL g hg, hL g⁻¹ (Y.inv_mem hg)⟩
  obtain ⟨U, W, hXU, hZW, hS⟩ := coprime_product_overgroup X Z hcidx hYS
  let X₀ := X.subgroupOf U
  let Z₀ := Z.subgroupOf W
  let Y₀ := X₀.prod Z₀
  let f : U × W →* A × B := U.subtype.prodMap W.subtype
  let ρ₀ := ρ.comp f
  have hfR : f.range = S := by
    rw [hS]
    ext x
    constructor
    · rintro ⟨⟨u, w⟩, rfl⟩
      exact ⟨u.property, w.property⟩
    · intro hx
      exact ⟨(⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩), Prod.ext rfl rfl⟩
  have hL₀ (g : U × W) : ∀ v ∈ L, ρ₀ g v ∈ L :=
    (show f g ∈ S from hfR ▸ (show f g ∈ f.range from ⟨g, rfl⟩)).1
  have hdiv : Nat.card (U × W) ∣ Nat.card (A × B) := by
    rw [Nat.card_prod, Nat.card_prod]
    exact Nat.mul_dvd_mul
      ((Subgroup.card_dvd_of_le (show U ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := A)).dvd)
      ((Subgroup.card_dvd_of_le (show W ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := B)).dvd)
  have hc₀ := hc.coprime_dvd_right hdiv
  have hu₀ := hu.coprime_dvd_left hdiv
  obtain ⟨c, hca, hc₁⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp
    (hi ▸ Subgroup.relIndex_dvd_index_of_le hXU)
  obtain ⟨d, hdb, hd₁⟩ := (Nat.dvd_prime_pow (Fact.out : r.Prime)).mp
    (hj ▸ Subgroup.relIndex_dvd_index_of_le hZW)
  have hY₀ : (quotientModuleAction ρ₀ L hL₀).comp Y₀.subtype = 1 := by
    apply MonoidHom.ext
    intro g
    apply LinearEquiv.ext
    intro v
    obtain ⟨x, rfl⟩ := L.mkQ_surjective v
    let y : Y := ⟨f g.val, ⟨g.property.1, g.property.2⟩⟩
    exact DFunLike.congr_fun (DFunLike.congr_fun hY y) (L.mkQ x)
  obtain ⟨χ, hχ⟩ := exists_covering_quadratic_character_of_invariant_trivial_bottom
    hp hc₀ hu₀ hqr (hA.to_subgroup U) (hB.to_subgroup W) X₀ Z₀ hc₁ hd₁ ρ₀ L hL₀ hd hY₀
  let T₀ := Multiplicative (Fin c → ZMod q) × Multiplicative (Fin d → ZMod r)
  obtain ⟨π, hπ⟩ := exists_surjective_elementary_product_of_le (q := q) (r := r) hca hdb
  let γ : T →* Kˣ := χ.comp π
  let I := {J : {J : Subgroup (A × B) // Y ≤ J} //
    let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
    2 < saturatedMovingPlaneCount ρ L J.val}
  let I₀ := {J : {J : Subgroup (U × W) // Y₀ ≤ J} //
    let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
    2 < saturatedMovingPlaneCount ρ₀ L J.val}
  have hJS (J : I) : J.val.val ≤ S := by
    let : Fintype (⊤ : Subgroup J.val.val) := Fintype.ofFinite _
    exact quadratic_mark_le_bottom_stabilizer hc hu ρ L hd J.val.val J.property
  have hmap (J : I) : (J.val.val.comap f).map f = J.val.val := by
    rw [Subgroup.map_comap_eq, hfR, inf_eq_right.mpr (hJS J)]
  let i (J : I) : I₀ := by
    let J₀ := J.val.val.comap f
    have hsub : Y₀ ≤ J₀ := by
      intro g hg
      exact J.val.property (show f g ∈ Y from ⟨hg.1, hg.2⟩)
    let : Fintype (⊤ : Subgroup J₀) := Fintype.ofFinite _
    let : Fintype (⊤ : Subgroup (J₀.map f)) := Fintype.ofFinite _
    have hm : 2 < saturatedMovingPlaneCount ρ L (J₀.map f) := by
      have hh : J₀.map f = J.val.val := hmap J
      have hm' : (fun H : Subgroup (A × B) =>
          let _ : Fintype (⊤ : Subgroup H) := Fintype.ofFinite _
          2 < saturatedMovingPlaneCount ρ L H) J.val.val := J.property
      exact (congrArg (fun H : Subgroup (A × B) =>
        let _ : Fintype (⊤ : Subgroup H) := Fintype.ofFinite _
        2 < saturatedMovingPlaneCount ρ L H) hh).mpr hm'
    exact ⟨⟨J₀, hsub⟩, quadratic_mark_of_projected_subgroup_map hc hu hc₀ ρ L f
      (fun g => hL₀ g) hd J₀ hm⟩
  have hinj : Function.Injective i := by
    intro J U he
    have hh : J.val.val.comap f = U.val.val.comap f :=
      congrArg (fun W : I₀ => W.val.val) he
    exact Subtype.ext (Subtype.ext ((hmap J).symm.trans
      ((congrArg (Subgroup.map f) hh).trans (hmap U))))
  have hmark : Nat.card I ≤ Nat.card {J : Subgroup T // γ.comp J.subtype ≠ 1} :=
    (Nat.card_le_card_of_injective i hinj).trans (hχ.trans (active_projection_card_le_of_surjective π hπ χ))
  obtain ⟨hT, _, e, _⟩ := two_prime_interval_model_preserves_character (K := K) hqr hA hB
    X Z hi hj (1 : A →* Kˣ) (1 : B →* Kˣ) (MonoidHom.one_comp _) (MonoidHom.one_comp _)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  let α := (extensionFieldUnitAction F K (K × K)).comp γ
  let M := Multiplicative (K × K) ⋊[linearActionMulAut α] T
  have hcomp := split_coprime_comparison_four_of_quadratic_marks hc hu
    (hc.coprime_dvd_right (hT.symm ▸ Y.index_dvd_card)) Y ρ L hL hd
    (GaloisField.finrank p (by decide)) hT (Finite.card_le_of_embedding e) γ hmark hp
  let fM : ULift.{u} M ≃* M := MulEquiv.ulift
  exact ⟨ULift.{u} M, inferInstance, (Nat.card_congr fM.toEquiv).trans hcomp.1,
    hcomp.2.trans_eq (Nat.card_congr fM.mapSubgroup.toEquiv).symm⟩

/-- Dimension-four comparison for a two-prime coprime projected product. -/
theorem split_coprime_two_prime_comparison_four
    {A B : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ X.prod Z, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (A × B)
    let B₀ := splitCoordinateSubgroup (X.prod Z) ρ L hL
    ∃ (M : Type u) (_ : Group M), Nat.card M = B₀.index ∧
      Nat.card {U : Subgroup E // B₀ ≤ U} ≤ Nat.card (Subgroup M) := by
  classical
  let Q := V ⧸ L
  let K := GaloisField p 2
  let Y := X.prod Z
  let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
  let M := Multiplicative Q × T
  by_cases hp : 5 ≤ p
  · by_cases hY : quotientModuleAction (ρ.comp Y.subtype) L (fun g => hL g.val g.property) = 1
    · exact split_coprime_two_prime_comparison_four_of_trivial_projected_bottom
        hp hc hu hqr hA hB X Z hi hj ρ L hL hd hY
    · obtain ⟨hT, _, e, _⟩ := two_prime_interval_model_preserves_character (K := K) hqr hA hB
        X Z hi hj (1 : A →* Kˣ) (1 : B →* Kˣ) (MonoidHom.one_comp _) (MonoidHom.one_comp _)
        (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      exact ⟨M, inferInstance, split_coprime_comparison_four_of_active_projected_bottom
        hc hu Y ρ L hL hd hY hT.symm (Finite.card_le_of_embedding e)⟩
  obtain ⟨hT, _, e, _⟩ := two_prime_interval_model_preserves_character (K := K) hqr hA hB
    X Z hi hj (1 : A →* Kˣ) (1 : B →* Kˣ) (MonoidHom.one_comp _) (MonoidHom.one_comp _)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  have hplanes (J : Subgroup (A × B)) :
      let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
      p = 2 ∨ saturatedMovingPlaneCount ρ L J ≤ 2 := by
    let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    by_cases h₂ : p = 2
    · exact Or.inl h₂
    right
    have hpodd := (Fact.out : p.Prime).eq_two_or_odd
    have h₃ : p = 3 := by have := (Fact.out : p.Prime).two_le; omega
    by_contra! hbad
    have hw := full_saturated_moving_rank_four_of_quadratic_mark hc hu ρ L hd J hbad
    have hdiv : Nat.card J ∣ Nat.card (A × B) :=
      (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := A × B)).dvd
    have hcJ := hc.coprime_dvd_right hdiv
    have huJ := hu.coprime_dvd_left hdiv
    have hplus : (Nat.card J).Coprime (p + 1) := by
      have h := huJ
      rw [h₃] at h ⊢
      exact h.pow_right 2
    let N := invariantSpan (ρ.comp J.subtype) L
    let : Finite (V ⧸ N) := Finite.of_surjective N.mkQ N.mkQ_surjective
    let τ := saturatedProjectionAction ρ L J
    exact not_has_isomorphic_moving_planes_of_coprime_prime_add_one hcJ huJ hplus τ
      (exists_equivariant_complementary_planes_of_two_lt_card hcJ huJ τ hw hbad)
  exact ⟨M, inferInstance, split_coprime_comparison_of_relative_dimension_ge_four hc hu Y ρ L hL
    hd.ge (fun J _ _ => hplanes J) hT.symm (Finite.card_le_of_embedding e)⟩

/-- Lift the dimension-four comparison through a coprime transitive restriction. -/
theorem coprime_two_prime_projected_comparison_four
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
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (H.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4):
    ∃ (M : Type) (_ : Group M), Nat.card M = H.index ∧
      Nat.card {U : Subgroup E // H ≤ U} ≤ Nat.card (Subgroup M) := by
  let F := ZMod p
  let Y := (H.map S.rightHom).subgroupOf P
  let L : Submodule F V := AddSubgroup.toZModSubmodule p (M := V) (H.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let E₀ := Multiplicative V ⋊[linearActionMulAut ρ] P
  let : Finite E₀ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hindex, i, _⟩ := coprime_restricted_linear_interval S H P hc ht
  let f := e.symm.toMonoidHom
  let ρ' := ρ.comp f
  let A' := Multiplicative V ⋊[linearActionMulAut ρ'] (A × B)
  have hY' : Y.comap f = X.prod Z :=
    (Subgroup.map_equiv_eq_comap_symm' e Y).symm.trans hY
  have hL₀ (k : A × B) (hk : k ∈ Y.comap f) : ∀ v ∈ L, ρ' k v ∈ L :=
    hL (f k) hk
  have hL₁ (k : A × B) (hk : k ∈ X.prod Z) : ∀ v ∈ L, ρ' k v ∈ L :=
    hL₀ k (hY'.symm ▸ hk)
  let C₀ := splitCoordinateSubgroup (Y.comap f) ρ' L hL₀
  let C₁ := splitCoordinateSubgroup (X.prod Z) ρ' L hL₁
  have he : C₀ = C₁ := by
    ext x
    change (_ ∧ x.right ∈ Y.comap f) ↔ (_ ∧ x.right ∈ X.prod Z)
    rw [hY']
  have hc' : p.Coprime (Nat.card (A × B)) := by rwa [← Nat.card_congr e.toEquiv]
  have hu' : (Nat.card (A × B)).Coprime (p - 1) := by rwa [← Nat.card_congr e.toEquiv]
  have hm := split_coprime_two_prime_comparison_four
    hc' hu' hqr hA hB X Z hi hj ρ' L hL₁ hd
  have hC : ∃ (M : Type) (_ : Group M), Nat.card M = C₀.index ∧
      Nat.card {J : Subgroup A' // C₀ ≤ J} ≤ Nat.card (Subgroup M) := by
    rw [he]
    exact hm
  obtain ⟨M, _, hcard, hcount⟩ :=
    lift_split_comparison_of_transitive_projection Y ρ L hL f e.symm.injective
      (fun g => ⟨e g, 1, Y.one_mem, (mul_one _).trans (e.symm_apply_apply g)⟩) hC
  exact ⟨M, inferInstance, hcard.trans hindex, (Finite.card_le_of_embedding i).trans hcount⟩

end LeftToSolve.MO242299
