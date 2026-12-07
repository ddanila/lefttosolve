import MixedCoprimeStabilizerComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

universe u

/-- Without field-unit primes, every projection is inactive in relative
dimension at most one. A central coefficient factor therefore suffices. -/
theorem split_coprime_comparison_of_relative_dimension_le_one
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) ≤ 1)
    (hi : Y.index = Nat.card T)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  apply split_total_comparison_of_uniform_projection_bounds Y ρ L hL hi he
  intro J
  dsimp only
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hcJ := hc.coprime_dvd_right hdiv
  have huJ := hu.coprime_dvd_left hdiv
  have hWinv (g : J) (v : V ⧸ M) (hv : v ∈ W) : τ g v ∈ W := by
    change subgroup_average (⊤ : Subgroup J) τ (τ g v) = 0
    rw [← subgroup_average_commutes, show subgroup_average (⊤ : Subgroup J) τ v = 0 from hv, map_zero]
  have hn := finrank_invariant_moving_section_ne_one hcJ huJ τ ⊥ W bot_le le_rfl
    (fun g v hv => by simpa only [Submodule.mem_bot, map_zero] using congrArg (τ g) hv) hWinv
  change Module.finrank F W - Module.finrank F (⊥ : Submodule F (V ⧸ M)) ≠ 1 at hn
  rw [finrank_bot, Nat.sub_zero] at hn
  have hquot := LinearMap.finrank_le_finrank_of_surjective
    (f := L.mapQ M LinearMap.id (le_invariantSpan _ _))
    (fun x => by obtain ⟨v, rfl⟩ := M.mkQ_surjective x; exact ⟨L.mkQ v, rfl⟩)
  have hw := ((Submodule.finrank_le W).trans hquot).trans hd
  change Module.finrank F W ≤ 1 at hw
  have hzero : Module.finrank F W = 0 := by omega
  have hW : W = ⊥ := Submodule.finrank_eq_zero.mp hzero
  exact split_coprime_projection_fiber_le_of_zero_moving_space hc Y J ρ L hL hW

/-- The central comparison lifts through a coprime transitive restriction
with any available comparison group for the projected interval. -/
theorem coprime_restricted_comparison_of_relative_dimension_le_one
    {G E V T : Type*} [Group G] [Finite G] [Group E] [Finite E] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (H : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P)) (hu : (Nat.card P).Coprime (p - 1))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ x ∈ H.map S.rightHom, t * x = g)
    (hi : ((H.map S.rightHom).subgroupOf P).index = Nat.card T)
    (he : Nat.card {J : Subgroup P // (H.map S.rightHom).subgroupOf P ≤ J} ≤ Nat.card (Subgroup T))
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (H.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) ≤ 1) :
    let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (H.comap S.inl).toAddSubgroup
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = H.index ∧ Nat.card {U : Subgroup E // H ≤ U} ≤ Nat.card (Subgroup D) := by
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (H.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp P.subtype)
  let Y := (H.map S.rightHom).subgroupOf P
  let E₀ := Multiplicative V ⋊[linearActionMulAut ρ] P
  let : Finite E₀ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hindex, i, _⟩ := coprime_restricted_linear_interval S H P hc ht
  obtain ⟨hcard, hcount⟩ :=
    split_coprime_comparison_of_relative_dimension_le_one hc hu Y ρ L hL hd hi he
  exact ⟨hcard.trans hindex, (Finite.card_le_of_embedding i).trans hcount⟩

/-- In relative dimension at most three, a proper moving rank fits the central
model. A full moving rank needs only the indicated single weight bound. -/
theorem split_coprime_projection_fiber_le_of_low_moving_rank_of_weight_bound
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (Y J : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) [Fintype (⊤ : Subgroup J)]
    (hd : Module.finrank (ZMod p) (V ⧸ L) ≤ 3) {weightBound : ℕ}
    (hcentral : Nat.card (Submodule (ZMod p) (V ⧸ L)) ≤ weightBound)
    (hfull :
      Module.finrank (ZMod p)
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        Module.finrank (ZMod p) (V ⧸ L) →
      p ^ Module.finrank (ZMod p) (V ⧸ L) + 1 ≤ weightBound) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      weightBound := by
  let F := ZMod p
  let Q := V ⧸ L
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule (⊤ : Subgroup J) τ
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  by_cases hW : W = ⊥
  · exact (split_coprime_projection_fiber_le_of_zero_moving_space hc Y J ρ L hL hW).trans hcentral
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hcJ := hc.coprime_dvd_right hdiv
  have huJ := hu.coprime_dvd_left hdiv
  have hWinv (g : J) (v : V ⧸ M) (hv : v ∈ W) : τ g v ∈ W := by
    change subgroup_average (⊤ : Subgroup J) τ (τ g v) = 0
    rw [← subgroup_average_commutes, show subgroup_average (⊤ : Subgroup J) τ v = 0 from hv, map_zero]
  have hn := finrank_invariant_moving_section_ne_one hcJ huJ τ ⊥ W bot_le le_rfl
    (fun g v hv => by simpa only [Submodule.mem_bot, map_zero] using congrArg (τ g) hv) hWinv
  change Module.finrank F W - Module.finrank F (⊥ : Submodule F (V ⧸ M)) ≠ 1 at hn
  rw [finrank_bot, Nat.sub_zero] at hn
  have hn₀ : 0 < Module.finrank F W :=
    Nat.pos_of_ne_zero (fun hz => hW (Submodule.finrank_eq_zero.mp hz))
  have hr := top_card_cast_ne_zero_of_coprime hcJ
  have hdim : Module.finrank F A + Module.finrank F W ≤ Module.finrank F Q := by
    rw [Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)]
    exact LinearMap.finrank_le_finrank_of_surjective (f := L.mapQ M LinearMap.id (le_invariantSpan _ _))
      (fun x => by obtain ⟨v, rfl⟩ := M.mkQ_surjective x; exact ⟨L.mkQ v, rfl⟩)
  change Module.finrank F Q ≤ 3 at hd
  have hsmall : Module.finrank F W ≤ 3 := by omega
  apply split_coprime_projection_fiber_le_of_irreducible_moving_space_of_weight_bound hc Y J ρ L hL
    ?_ (fun D hDW hD => small_moving_invariant_submodule_eq_bot_or_top hcJ huJ τ hsmall D hDW hD)
  change Nat.card (Submodule F A) * (p ^ Module.finrank F W + 1) ≤ weightBound
  by_cases hm : Module.finrank F W = Module.finrank F Q
  · have hA := (full_saturated_moving_rank_forces_invariant_bottom J hcJ ρ L hm).2
    change A = ⊥ at hA
    have hcA : Nat.card (Submodule F A) ≤ 1 := by
      have hAz : Module.finrank F A = 0 := by rw [hA, finrank_bot]
      let : Subsingleton A := finrank_zero_iff.mp hAz
      exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    calc
      _ ≤ 1 * (p ^ Module.finrank F W + 1) := Nat.mul_le_mul_right _ hcA
      _ = p ^ Module.finrank F Q + 1 := by rw [one_mul, hm]
      _ ≤ _ := hfull hm
  · exact (card_submodule_mul_pow_add_one_le_of_small_moving_and_padding
      (m := Module.finrank F W) (V := Q) (by omega) hsmall
      (show Module.finrank F W < Module.finrank F Q by omega)
      (show Module.finrank F Q < 2 * Module.finrank F W by omega) hdim).trans hcentral

/-- The central model handles dimensions two and three in small characteristic
and whenever all nonzero saturated moving spaces have proper rank. -/
theorem split_coprime_comparison_of_low_moving_rank
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) ≤ 3)
    (hsmall : p ≤ Module.finrank (ZMod p) (V ⧸ L) ∨ ∀ J : Subgroup G, Y ≤ J →
      let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
      Module.finrank (ZMod p)
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker <
        Module.finrank (ZMod p) (V ⧸ L))
    (hi : Y.index = Nat.card T)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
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
  apply split_coprime_projection_fiber_le_of_low_moving_rank_of_weight_bound hc hu Y J ρ L hL hd le_rfl
  intro hw
  rcases hsmall with hp | hs
  swap
  · exact ((hs J hYJ).ne hw).elim
  have hp₂ := (Fact.out : p.Prime).two_le
  rcases (show Module.finrank (ZMod p) (V ⧸ L) = 2 ∨
      Module.finrank (ZMod p) (V ⧸ L) = 3 by omega) with hd₂ | hd₃
  · have hp' : p = 2 := by omega
    exact (show p ^ Module.finrank (ZMod p) (V ⧸ L) + 1 ≤ p + 3 by rw [hd₂, hp']; decide).trans
      (prime_add_three_le_card_submodules_finrank_two hd₂)
  · have hp' : p = 2 ∨ p = 3 := by omega
    have hh : p ^ Module.finrank (ZMod p) (V ⧸ L) + 1 ≤ 2 * (p ^ 2 + p + 1) + 2 := by
      rw [hd₃]
      rcases hp' with h | h <;> rw [h] <;> decide
    exact hh.trans (twice_projective_plane_add_two_le_card_submodules_finrank_three hd₃)

/-- The excess over the central bound in relative dimensions two and three
can be charged entirely to projections with full saturated moving rank. -/
theorem split_coprime_interval_card_le_of_full_low_moving_rank
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) ≤ 3) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
    let R := p ^ Module.finrank (ZMod p) (V ⧸ L) + 1
    let P (J : Subgroup G) :=
      let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
      Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup J)
        (saturatedProjectionAction ρ L J)).ker = Module.finrank (ZMod p) (V ⧸ L)
    Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card {J : Subgroup G // Y ≤ J} +
      (R - C) * Nat.card {J : {J : Subgroup G // Y ≤ J} // P J.val} := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
  let R := p ^ Module.finrank (ZMod p) (V ⧸ L) + 1
  let P (J : Subgroup G) :=
    let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup J)
      (saturatedProjectionAction ρ L J)).ker = Module.finrank (ZMod p) (V ⧸ L)
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  apply split_interval_card_le_of_marked_projection_bounds Y ρ L hL P C (R - C)
  intro J
  change Nat.card {U : {U : Subgroup E // B ≤ U} // U.val.map SemidirectProduct.rightHom = J} ≤ _
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  classical
  by_cases hm : P J
  · rw [if_pos hm]
    apply split_coprime_projection_fiber_le_of_low_moving_rank_of_weight_bound hc hu Y J ρ L hL hd
      (Nat.le_add_right C (R - C))
    intro _
    change R ≤ C + (R - C)
    omega
  · rw [if_neg hm, add_zero]
    exact split_coprime_projection_fiber_le_of_low_moving_rank_of_weight_bound hc hu Y J ρ L hL hd le_rfl
      (fun hw => (hm hw).elim)

/-- The zero and whole scalar submodules account for the full marked
weight in a single extension-field coefficient block. -/
theorem coprime_field_model_card_ge_of_active_projection_count
    {G K : Type*} [Group G] [Finite G] [Field K] [Finite K]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hc : p.Coprime (Nat.card G)) (hK : Module.finrank (ZMod p) K = d) (χ : G →* Kˣ)
    (hsize : Nat.card (Submodule (ZMod p) K) ≤ p ^ d + 1) :
    let C₀ := Nat.card (Submodule (ZMod p) K)
    let ρ := (extensionFieldUnitAction (ZMod p) K K).comp χ
    C₀ * Nat.card (Subgroup G) + (p ^ d + 1 - C₀) *
      Nat.card {J : Subgroup G // χ.comp J.subtype ≠ 1} ≤
        Nat.card (Subgroup (Multiplicative K ⋊[linearActionMulAut ρ] G)) := by
  classical
  let F := ZMod p
  let ρ := (extensionFieldUnitAction F K K).comp χ
  refine coprime_split_model_card_ge_of_marked_projection_bounds hc ρ
    (fun J => χ.comp J.subtype ≠ 1) hsize ?_ ?_
  · intro J h
    apply MonoidHom.ext
    intro g
    change extensionFieldUnitAction F K K (χ g.val) = 1
    have hg : χ g.val = 1 := DFunLike.congr_fun (not_not.mp h) g
    rw [hg, map_one]
  · intro J hJ _
    let T := {z : SplitIntervalCoordinates ⊥ ρ ⊥ // z.val.1 = J}
    let D (b : Bool) : Submodule K K := if b then ⊥ else ⊤
    let f (b : Bool) : T := ⟨scalarModelCoordinate (p := p) χ J (D b), rfl⟩
    have hf : Function.Injective f := by
      intro b c h
      have hh := Submodule.restrictScalars_injective F K K (congrArg (fun z : T => z.val.val.2) h)
      change D b = D c at hh
      have hne : (⊥ : Submodule K K) ≠ ⊤ := bot_ne_top
      cases b <;> cases c
      · rfl
      · exact (hne hh.symm).elim
      · exact (hne hh).elim
      · rfl
    let : Fintype K := Fintype.ofFinite _
    have hcard : Nat.card K = p ^ d := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card, hK]
    have hbot : splitCoordinateMultiplicity ⊥ ρ ⊥ (f true).val = p ^ d := by
      change splitCoordinateMultiplicity ⊥ ρ ⊥ (scalarModelCoordinate (p := p) χ J ⊥) = _
      rw [scalarModelCoordinate_multiplicity_of_active χ J ⊥ hJ, Submodule.restrictScalars_bot]
      exact (Nat.card_congr (Submodule.quotEquivOfEqBot _ rfl).toEquiv).trans hcard
    have htop : splitCoordinateMultiplicity ⊥ ρ ⊥ (f false).val = 1 := by
      change splitCoordinateMultiplicity ⊥ ρ ⊥ (scalarModelCoordinate (p := p) χ J ⊤) = 1
      rw [scalarModelCoordinate_multiplicity_of_active χ J ⊤ hJ, Submodule.restrictScalars_top]
      exact Nat.card_unique
    calc
      _ = ∑ b : Bool, splitCoordinateMultiplicity ⊥ ρ ⊥ (f b).val := by
        rw [Fintype.sum_bool, hbot, htop, add_comm]
      _ = ∑ z ∈ Finset.univ.image f, splitCoordinateMultiplicity ⊥ ρ ⊥ z.val := by
        rw [Finset.sum_image hf.injOn]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- A single field block compares a low-dimensional interval once the
projected comparison supplies enough active subgroups. -/
theorem split_coprime_comparison_of_low_moving_rank_marks
    {G V T K : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] [Field K] [Finite K]
    {p d : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Algebra (ZMod p) K]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (hT : p.Coprime (Nat.card T)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = d) (hd₃ : d ≤ 3) (hK : Module.finrank (ZMod p) K = d)
    (hi : Nat.card T = Y.index)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T))
    (χ : T →* Kˣ) (hsize : Nat.card (Submodule (ZMod p) K) ≤ p ^ d + 1)
    (hmark :
      Nat.card {J : {J : Subgroup G // Y ≤ J} //
        let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
        Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup J.val)
          (saturatedProjectionAction ρ L J.val)).ker = d} ≤
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1}) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let σ := (extensionFieldUnitAction (ZMod p) K K).comp χ
    let D := Multiplicative K ⋊[linearActionMulAut σ] T
    Nat.card D = B.index ∧ Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let σ := (extensionFieldUnitAction F K K).comp χ
  let D := Multiplicative K ⋊[linearActionMulAut σ] T
  let C := Nat.card (Submodule F Q)
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let e : Q ≃ₗ[F] K := LinearEquiv.ofFinrankEq _ _ (hd.trans hK.symm)
  have hC : C = Nat.card (Submodule F K) :=
    Nat.card_congr (Submodule.orderIsoMapComap e).toEquiv
  have hs := split_coprime_interval_card_le_of_full_low_moving_rank hc hu Y ρ L hL (hd.trans_le hd₃)
  rw [hd] at hs
  have hbound := hs.trans (Nat.add_le_add (Nat.mul_le_mul_left C he) (Nat.mul_le_mul_left (p ^ d + 1 - C) hmark))
  change _ ≤ C * Nat.card (Subgroup T) + (p ^ d + 1 - C) * Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1}
    at hbound
  rw [hC] at hbound
  refine ⟨?_, hbound.trans (coprime_field_model_card_ge_of_active_projection_count hT hK χ hsize)⟩
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hi,
    ← Subgroup.relIndex_top_right B, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, htop, finrank_top]
  have hLrank := L.finrank_quotient_add_finrank
  change Module.finrank F Q + Module.finrank F L = Module.finrank F V at hLrank
  have hcard : Nat.card K = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [← Nat.card_congr e.toEquiv, Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
    rw [show Module.finrank F V - Module.finrank F L = Module.finrank F Q by omega]
  exact congrArg (· * Y.index) hcard

/-- A full moving projection in dimension two or three is irreducible and
acts nontrivially on the quotient by the original bottom. -/
theorem irreducible_quotient_action_of_full_low_moving_rank
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (J : Subgroup G) [Fintype (⊤ : Subgroup J)]
    (hL : ∀ g : J, ∀ v ∈ L, (ρ.comp J.subtype) g v ∈ L)
    (hd₀ : 0 < Module.finrank (ZMod p) (V ⧸ L)) (hd₃ : Module.finrank (ZMod p) (V ⧸ L) ≤ 3)
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup J)
      (saturatedProjectionAction ρ L J)).ker = Module.finrank (ZMod p) (V ⧸ L)) :
    let β := quotientModuleAction (ρ.comp J.subtype) L hL
    (∀ D : Submodule (ZMod p) (V ⧸ L), (∀ g, ∀ v ∈ D, β g v ∈ D) → D = ⊥ ∨ D = ⊤) ∧
      β ≠ 1 := by
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction (ρ.comp J.subtype) L hL
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Nontrivial Q := nontrivial_of_finrank_pos (R := F) hd₀
  have hdiv : Nat.card J ∣ Nat.card G :=
    (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
  have hcJ := hc.coprime_dvd_right hdiv
  have huJ := hu.coprime_dvd_left hdiv
  obtain ⟨hM, hfixed⟩ := full_saturated_moving_rank_forces_invariant_bottom J hcJ ρ L hw
  let e := L.quotEquivOfEq M hM.symm
  have he (g : J) (v : Q) : e (β g v) = τ g (e v) := by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective v
    rfl
  have hW : W = ⊤ := by
    have hh := (isCompl_fixed_averaging_kernel (⊤ : Subgroup J) τ (top_card_cast_ne_zero_of_coprime hcJ)).sup_eq_top
    change linear_fixed_submodule (⊤ : Subgroup J) τ ⊔ W = ⊤ at hh
    rw [hfixed, bot_sup_eq] at hh
    exact hh
  constructor
  · intro D hD
    let D' := D.map e.toLinearMap
    have hD' (g : J) (v : V ⧸ M) (hv : v ∈ D') : τ g v ∈ D' := by
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
      exact Submodule.mem_map.mpr ⟨β g x, hD g x hx, he g x⟩
    have hle : D' ≤ W := hW.symm ▸ le_top
    have hsmall : Module.finrank F W ≤ 3 := hw.trans_le hd₃
    rcases small_moving_invariant_submodule_eq_bot_or_top hcJ huJ τ hsmall D' hle hD' with h0 | h1
    · left
      apply Submodule.map_injective_of_injective e.injective
      exact h0.trans (Submodule.map_bot _).symm
    · right
      apply Submodule.map_injective_of_injective e.injective
      have ht : (⊤ : Submodule F Q).map e.toLinearMap = ⊤ := by
        rw [Submodule.map_top]
        exact LinearMap.range_eq_top.mpr e.surjective
      exact (h1.trans hW).trans ht.symm
  · intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : Q)
    have hmem : e v ∈ linear_fixed_submodule (⊤ : Subgroup J) τ := by
      intro g _
      rw [← he g v, show β = 1 from h]
      rfl
    rw [hfixed] at hmem
    have hz : e v = 0 := hmem
    exact hv (e.injective (hz.trans (map_zero e).symm))

/-- For an invariant bottom with trivial projected bottom action, a marked
projection forces the whole quotient action to be irreducible. Its cyclic image
then supplies the two factors' marks in relative dimensions two and three. -/
theorem exists_covering_low_rank_character_of_invariant_trivial_bottom
    {A B : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b d : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = d)
    (hp : (d = 2 ∧ 3 ≤ p) ∨ (d = 3 ∧ 5 ≤ p))
    (hY : (quotientModuleAction ρ L hL).comp (X.prod Z).subtype = 1) :
    let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
    Nat.card T = (X.prod Z).index ∧
    Nat.card {J : Subgroup (A × B) // X.prod Z ≤ J} ≤ Nat.card (Subgroup T) ∧
    ∃ χ : T →* (GaloisField p d)ˣ,
      Nat.card {J : {J : Subgroup (A × B) // X.prod Z ≤ J} //
        let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
        Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup J.val)
          (saturatedProjectionAction ρ L J.val)).ker = d} ≤
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let Y := X.prod Z
  let K := GaloisField p d
  let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
  have hdpos : 0 < d := by omega
  have hd₃ : d ≤ 3 := by omega
  have hprime : d.Prime := by rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Nontrivial Q := nontrivial_of_finrank_pos (R := F) (hd.symm ▸ hdpos)
  let β := quotientModuleAction ρ L hL
  let P (J : {J : Subgroup (A × B) // Y ≤ J}) :=
    let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
    Module.finrank F (subgroup_average (⊤ : Subgroup J.val)
      (saturatedProjectionAction ρ L J.val)).ker = d
  have hK : Module.finrank F K = d := GaloisField.finrank p hdpos.ne'
  have hJ (J : {J : Subgroup (A × B) // Y ≤ J}) (hm : P J) :
      (∀ D : Submodule F Q, (∀ g : J.val, ∀ v ∈ D, β g.val v ∈ D) → D = ⊥ ∨ D = ⊤) ∧
        β.comp J.val.subtype ≠ 1 := by
    let : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
    have hs := irreducible_quotient_action_of_full_low_moving_rank hc hu ρ L J.val
      (fun g => hL g.val) (hd.symm ▸ hdpos) (hd.trans_le hd₃) (hm.trans hd.symm)
    have ht : quotientModuleAction (ρ.comp J.val.subtype) L (fun g => hL g.val) = β.comp J.val.subtype := by
      apply MonoidHom.ext
      intro g
      apply LinearEquiv.ext
      intro v
      obtain ⟨x, rfl⟩ := L.mkQ_surjective v
      rfl
    change _ ∧ quotientModuleAction (ρ.comp J.val.subtype) L (fun g => hL g.val) ≠ 1 at hs
    exact ⟨fun D hD => hs.1 D hD, ht ▸ hs.2⟩
  by_cases hm : Nonempty {J // P J}
  swap
  · obtain ⟨hT, χ, e, _⟩ := two_prime_interval_model_preserves_character (K := K) hqr hA hB
      X Z hi hj (1 : A →* Kˣ) (1 : B →* Kˣ) (MonoidHom.one_comp _) (MonoidHom.one_comp _)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim)
    let : IsEmpty {J // P J} := not_nonempty_iff.mp hm
    refine ⟨hT, Finite.card_le_of_embedding e, χ, ?_⟩
    rw [Finite.card_eq_zero_iff.mpr (inferInstance : IsEmpty {J // P J})]
    exact Nat.zero_le _
  obtain ⟨⟨J, hmark⟩⟩ := hm
  let : Group.IsNilpotent A := hA.isNilpotent
  let : Group.IsNilpotent B := hB.isNilpotent
  obtain ⟨hcyc, hcard⟩ := cyclic_range_and_card_dvd_of_irreducible_nilpotent_action β
    (Or.inr ⟨hd.symm ▸ hprime, hu⟩) (fun D hD => (hJ J hmark).1 D (fun g => hD g.val))
  let : IsCyclic β.range := hcyc
  let : CommGroup β.range := IsCyclic.commGroup
  let : Finite β.range := Finite.of_surjective β.rangeRestrict β.rangeRestrict_surjective
  let χA := β.rangeRestrict.comp (MonoidHom.inl A B)
  let χB := β.rangeRestrict.comp (MonoidHom.inr A B)
  have hX : χA.comp X.subtype = 1 := by
    apply MonoidHom.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun hY (⟨(x.val, 1), ⟨x.property, Z.one_mem⟩⟩ : Y))
  have hZ : χB.comp Z.subtype = 1 := by
    apply MonoidHom.ext
    intro z
    exact Subtype.ext (DFunLike.congr_fun hY (⟨(1, z.val), ⟨X.one_mem, z.property⟩⟩ : Y))
  have hKcard : Nat.card K = p ^ d := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod, hK]
  change Nat.card β.range ∣ p ^ Module.finrank F Q - 1 at hcard
  rw [hd, ← hKcard] at hcard
  obtain ⟨hT, γ, e, hγ⟩ := two_prime_interval_model_preserves_character (K := K) hqr hA hB
    X Z hi hj χA χB hX hZ (exists_factor_mark_of_nontrivial hA χA hcard)
      (exists_factor_mark_of_nontrivial hB χB hcard)
  have hχ : χA.coprod χB = β.rangeRestrict := by
    apply MonoidHom.ext
    intro g
    apply Subtype.ext
    change β (g.1, 1) * β (1, g.2) = β g
    rw [← map_mul]
    simp
  let f (z : {J // P J}) : {J : Subgroup T // γ.comp J.subtype ≠ 1} :=
    ⟨e z.val, hγ z.val (fun h => (hJ z.val z.property).2 (by
      rw [hχ] at h
      apply MonoidHom.ext
      intro g
      exact congrArg Subtype.val (DFunLike.congr_fun h g)))⟩
  exact ⟨hT, Finite.card_le_of_embedding e, γ,
    Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))⟩

/-- A nontrivial projected bottom gives unit multiplicity whenever the
low-rank projection has an irreducible nilpotent action. -/
theorem split_coprime_comparison_of_low_rank_of_active_bottom
    {G V T : Type*} [Group G] [Finite G] [Group.IsNilpotent G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2 ∨ Module.finrank (ZMod p) (V ⧸ L) = 3)
    (hY : quotientModuleAction (ρ.comp Y.subtype) L (fun g => hL g.val g.property) ≠ 1)
    (hi : Y.index = Nat.card T)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × T
    Nat.card D = B.index ∧ Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  change Module.finrank F Q = 2 ∨ Module.finrank F Q = 3 at hd
  have hdpos : 0 < Module.finrank F Q := by omega
  have hd₃ : Module.finrank F Q ≤ 3 := by omega
  have hdprime : (Module.finrank F Q).Prime := by rcases hd with h | h <;> rw [h] <;> decide
  let : Nontrivial Q := nontrivial_of_finrank_pos (R := F) hdpos
  apply split_total_comparison_of_uniform_projection_bounds Y ρ L hL hi he
  intro J
  change Nat.card {U : {U : Subgroup E // B ≤ U} // U.val.map SemidirectProduct.rightHom = J} ≤ _
  by_cases hYJ : Y ≤ J
  swap
  · have hm : IsEmpty {U : {U : Subgroup E // B ≤ U} //
        U.val.map SemidirectProduct.rightHom = J} := ⟨fun U =>
      hYJ (U.property ▸ (splitIntervalCoordinates Y ρ L hL U.val).property.1)⟩
    rw [Finite.card_eq_zero_iff.mpr hm]
    exact Nat.zero_le _
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let W := (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker
  by_cases hw : Module.finrank F W = Module.finrank F Q
  swap
  · exact split_coprime_projection_fiber_le_of_low_moving_rank_of_weight_bound hc hu Y J ρ L hL hd₃
      le_rfl (fun h => (hw h).elim)
  have hdiv : Nat.card J ∣ Nat.card G := Subgroup.card_subgroup_dvd_card J
  have hLJ (g : J) : ∀ v ∈ L, (ρ.comp J.subtype) g v ∈ L := by
    have hM := (full_saturated_moving_rank_forces_invariant_bottom J (hc.coprime_dvd_right hdiv) ρ L hw).1
    exact hM ▸ invariantSpan_invariant (ρ.comp J.subtype) L g
  let β := quotientModuleAction (ρ.comp J.subtype) L hLJ
  let α := quotientModuleAction (ρ.comp Y.subtype) L (fun g => hL g.val g.property)
  let j (g : Y) : J := ⟨g.val, hYJ g.property⟩
  have hj (g : Y) (v : Q) : β (j g) v = α g v := by
    obtain ⟨v, rfl⟩ := L.mkQ_surjective v
    rfl
  have hirr := (irreducible_quotient_action_of_full_low_moving_rank hc hu ρ L J hLJ hdpos hd₃ hw).1
  let : IsCyclic β.range := (cyclic_range_and_card_dvd_of_irreducible_nilpotent_action β
    (Or.inr ⟨hdprime, hu.coprime_dvd_left hdiv⟩) hirr).1
  let U := linear_fixed_submodule (⊤ : Subgroup Y) α
  have hU (g : J) (v : Q) (hv : v ∈ U) : β g v ∈ U := by
    intro x hx
    have hcomm : β (j x) * β g = β g * β (j x) :=
      congrArg Subtype.val (IsMulCommutative.is_comm.comm (β.rangeRestrict (j x)) (β.rangeRestrict g))
    rw [← hj x, ← LinearEquiv.mul_apply, hcomm, LinearEquiv.mul_apply, hj x, hv x hx]
  have hfix : U = ⊥ := by
    rcases hirr U hU with h | h
    · exact h
    · exfalso
      apply hY
      apply MonoidHom.ext
      intro g
      apply LinearEquiv.ext
      intro v
      exact (show v ∈ U from h.symm ▸ Submodule.mem_top) g (Subgroup.mem_top g)
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L hL
    (coprime_relative_index_cast_ne_zero hc Y) J]
  exact split_projection_coordinate_sum_le_of_unit_multiplicity Y ρ L J
    (fun z => splitCoordinateMultiplicity_eq_one_of_zero_projected_bottom_fixed hc Y ρ L hL z.val hfix)

/-- Pulling a full moving projection back along a subgroup map preserves its rank. -/
theorem full_saturated_moving_rank_of_projected_subgroup_map
    {G G₀ V : Type*} [Group G] [Finite G] [Group G₀] [Finite G₀] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G))
    (hc₀ : p.Coprime (Nat.card G₀))
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (f : G₀ →* G)
    (hL : ∀ g, ∀ v ∈ L, ρ (f g) v ∈ L)
    (J : Subgroup G₀) [Fintype (⊤ : Subgroup J)] [Fintype (⊤ : Subgroup (J.map f))]
    (hm : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup (J.map f))
      (saturatedProjectionAction ρ L (J.map f))).ker = Module.finrank (ZMod p) (V ⧸ L)) :
    Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup J)
      (saturatedProjectionAction (ρ.comp f) L J)).ker = Module.finrank (ZMod p) (V ⧸ L) := by
  let F := ZMod p
  let U := J.map f
  let q := f.subgroupMap J
  let M := invariantSpan (ρ.comp U.subtype) L
  let M₀ := invariantSpan ((ρ.comp f).comp J.subtype) L
  let τ := saturatedProjectionAction ρ L U
  let τ₀ := saturatedProjectionAction (ρ.comp f) L J
  let W₀ := (subgroup_average (⊤ : Subgroup J) τ₀).ker
  let A := linear_fixed_submodule (⊤ : Subgroup U) τ
  let A₀ := linear_fixed_submodule (⊤ : Subgroup J) τ₀
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ M₀) := Finite.of_surjective M₀.mkQ M₀.mkQ_surjective
  have hcU := hc.coprime_dvd_right
    ((Subgroup.card_dvd_of_le (show U ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd)
  have hcJ := hc₀.coprime_dvd_right
    ((Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G₀)).dvd)
  obtain ⟨hM, hA⟩ := full_saturated_moving_rank_forces_invariant_bottom U hcU ρ L hm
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
  change Module.finrank F W₀ = Module.finrank F (V ⧸ L)
  rw [hW₀, finrank_top]
  exact (M₀.quotEquivOfEq L hM₀).finrank_eq

/-- For trivial projected bottom action, all full moving projections lie
in the bottom stabilizer, whose character pulls back to the full model. -/
theorem split_coprime_two_prime_comparison_of_low_rank_of_trivial_projected_bottom
    {A B : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b d : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hp : (d = 2 ∧ 3 ≤ p) ∨ (d = 3 ∧ 5 ≤ p)) (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ X.prod Z, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) = d)
    (hY : quotientModuleAction (ρ.comp (X.prod Z).subtype) L (fun g => hL g.val g.property) = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (A × B)
    let B₀ := splitCoordinateSubgroup (X.prod Z) ρ L hL
    ∃ (M : Type u) (_ : Group M), Nat.card M = B₀.index ∧
      Nat.card {U : Subgroup E // B₀ ≤ U} ≤ Nat.card (Subgroup M) := by
  classical
  let F := ZMod p
  let K := GaloisField p d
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
  obtain ⟨b₀, hdb, hd₁⟩ := (Nat.dvd_prime_pow (Fact.out : r.Prime)).mp
    (hj ▸ Subgroup.relIndex_dvd_index_of_le hZW)
  have hY₀ : (quotientModuleAction ρ₀ L hL₀).comp Y₀.subtype = 1 := by
    apply MonoidHom.ext
    intro g
    apply LinearEquiv.ext
    intro v
    obtain ⟨x, rfl⟩ := L.mkQ_surjective v
    let y : Y := ⟨f g.val, ⟨g.property.1, g.property.2⟩⟩
    exact DFunLike.congr_fun (DFunLike.congr_fun hY y) (L.mkQ x)
  obtain ⟨_, _, χ, hχ⟩ := exists_covering_low_rank_character_of_invariant_trivial_bottom
    hc₀ hu₀ hqr (hA.to_subgroup U) (hB.to_subgroup W) X₀ Z₀ hc₁ hd₁ ρ₀ L hL₀ hd hp hY₀
  let T₀ := Multiplicative (Fin c → ZMod q) × Multiplicative (Fin b₀ → ZMod r)
  obtain ⟨π, hπ⟩ := exists_surjective_elementary_product_of_le (q := q) (r := r) hca hdb
  let γ : T →* Kˣ := χ.comp π
  let I := {J : {J : Subgroup (A × B) // Y ≤ J} //
    let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
    Module.finrank F (subgroup_average (⊤ : Subgroup J.val) (saturatedProjectionAction ρ L J.val)).ker = d}
  let I₀ := {J : {J : Subgroup (U × W) // Y₀ ≤ J} //
    let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
    Module.finrank F (subgroup_average (⊤ : Subgroup J.val) (saturatedProjectionAction ρ₀ L J.val)).ker = d}
  have hJS (J : I) : J.val.val ≤ S := by
    let : Fintype (⊤ : Subgroup J.val.val) := Fintype.ofFinite _
    have hw := J.property.trans hd.symm
    have hcJ := hc.coprime_dvd_right (Subgroup.card_subgroup_dvd_card J.val.val)
    have hM := (full_saturated_moving_rank_forces_invariant_bottom J.val.val hcJ ρ L hw).1
    have hstab (g : J.val.val) (v : V) (hv : v ∈ L) : ρ g.val v ∈ L := by
      have hh := invariantSpan_invariant (ρ.comp J.val.val.subtype) L g v (le_invariantSpan _ _ hv)
      rw [hM] at hh
      exact hh
    intro g hg
    exact ⟨hstab ⟨g, hg⟩, hstab ⟨g⁻¹, J.val.val.inv_mem hg⟩⟩
  have hmap (J : I) : (J.val.val.comap f).map f = J.val.val := by
    rw [Subgroup.map_comap_eq, hfR, inf_eq_right.mpr (hJS J)]
  let i (J : I) : I₀ := by
    let J₀ := J.val.val.comap f
    have hsub : Y₀ ≤ J₀ := by
      intro g hg
      exact J.val.property (show f g ∈ Y from ⟨hg.1, hg.2⟩)
    let : Fintype (⊤ : Subgroup J₀) := Fintype.ofFinite _
    let : Fintype (⊤ : Subgroup (J₀.map f)) := Fintype.ofFinite _
    have hm : Module.finrank F (subgroup_average (⊤ : Subgroup (J₀.map f)) (saturatedProjectionAction ρ L (J₀.map f))).ker = d := by
      have hh : J₀.map f = J.val.val := hmap J
      have hm' : (fun H : Subgroup (A × B) =>
          let _ : Fintype (⊤ : Subgroup H) := Fintype.ofFinite _
          Module.finrank F (subgroup_average (⊤ : Subgroup H) (saturatedProjectionAction ρ L H)).ker = d) J.val.val := J.property
      exact (congrArg (fun H : Subgroup (A × B) =>
        let _ : Fintype (⊤ : Subgroup H) := Fintype.ofFinite _
        Module.finrank F (subgroup_average (⊤ : Subgroup H) (saturatedProjectionAction ρ L H)).ker = d) hh).mpr hm'
    exact ⟨⟨J₀, hsub⟩, (full_saturated_moving_rank_of_projected_subgroup_map hc hc₀ ρ L f
      (fun g => hL₀ g) J₀ (hm.trans hd.symm)).trans hd⟩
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
  let α := (extensionFieldUnitAction F K K).comp γ
  let M := Multiplicative K ⋊[linearActionMulAut α] T
  have hK : Module.finrank F K = d := GaloisField.finrank p (by omega)
  have hcomp := split_coprime_comparison_of_low_moving_rank_marks hc hu
    (hc.coprime_dvd_right (hT.symm ▸ Y.index_dvd_card)) Y ρ L hL hd (by omega)
    hK hT (Finite.card_le_of_embedding e) γ (card_submodule_finrank_low_le_field_weight hK hp) hmark
  let fM : ULift.{u} M ≃* M := MulEquiv.ulift
  exact ⟨ULift.{u} M, inferInstance, (Nat.card_congr fM.toEquiv).trans hcomp.1,
    hcomp.2.trans_eq (Nat.card_congr fM.mapSubgroup.toEquiv).symm⟩

/-- The two-prime coprime comparison in every relative dimension at most three. -/
theorem split_coprime_two_prime_comparison_of_low_rank
    {A B : Type*} {V : Type u} [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card (A × B))) (hu : (Nat.card (A × B)).Coprime (p - 1))
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (X : Subgroup A) (Z : Subgroup B) (hi : X.index = q ^ a) (hj : Z.index = r ^ b)
    (ρ : A × B →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ X.prod Z, ∀ v ∈ L, ρ g v ∈ L) (hd : Module.finrank (ZMod p) (V ⧸ L) ≤ 3) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (A × B)
    let B₀ := splitCoordinateSubgroup (X.prod Z) ρ L hL
    ∃ (M : Type u) (_ : Group M), Nat.card M = B₀.index ∧
      Nat.card {U : Subgroup E // B₀ ≤ U} ≤ Nat.card (Subgroup M) := by
  let F := ZMod p
  let Q := V ⧸ L
  let Y := X.prod Z
  let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
  let M := Multiplicative Q × T
  let d := Module.finrank F Q
  obtain ⟨hT, _, e, _⟩ := two_prime_interval_model_preserves_character (K := F) hqr hA hB
    X Z hi hj (1 : A →* Fˣ) (1 : B →* Fˣ) (MonoidHom.one_comp _) (MonoidHom.one_comp _)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  have he := Finite.card_le_of_embedding e
  change d ≤ 3 at hd
  by_cases hd₁ : d ≤ 1
  · exact ⟨M, inferInstance, split_coprime_comparison_of_relative_dimension_le_one hc hu Y ρ L hL hd₁ hT.symm he⟩
  have hd₂₃ : d = 2 ∨ d = 3 := by omega
  by_cases hp : (d = 2 ∧ 3 ≤ p) ∨ (d = 3 ∧ 5 ≤ p)
  · by_cases hY : quotientModuleAction (ρ.comp Y.subtype) L (fun g => hL g.val g.property) = 1
    · exact split_coprime_two_prime_comparison_of_low_rank_of_trivial_projected_bottom
        hp hc hu hqr hA hB X Z hi hj ρ L hL rfl hY
    · let : Group.IsNilpotent A := hA.isNilpotent
      let : Group.IsNilpotent B := hB.isNilpotent
      exact ⟨M, inferInstance, split_coprime_comparison_of_low_rank_of_active_bottom
        hc hu Y ρ L hL hd₂₃ hY hT.symm he⟩
  have hsmall : p ≤ d := by
    have := (Fact.out : p.Prime).eq_two_or_odd
    omega
  exact ⟨M, inferInstance, split_coprime_comparison_of_low_moving_rank hc hu Y ρ L hL
    hd (Or.inl hsmall) hT.symm he⟩

/-- Lift the low-dimensional comparison through a coprime transitive restriction. -/
theorem coprime_two_prime_projected_comparison_of_low_rank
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
      Module.finrank (ZMod p) (V ⧸ L) ≤ 3):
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
  have hm := split_coprime_two_prime_comparison_of_low_rank
    hc' hu' hqr hA hB X Z hi hj ρ' L hL₁ hd
  have hC : ∃ (M : Type) (_ : Group M), Nat.card M = C₀.index ∧
      Nat.card {J : Subgroup A' // C₀ ≤ J} ≤ Nat.card (Subgroup M) := by
    rw [he]
    exact hm
  obtain ⟨M, _, hcard, hcount⟩ :=
    lift_split_comparison_of_transitive_projection Y ρ L hL f e.symm.injective
      (fun g => ⟨e g, 1, Y.one_mem, (mul_one _).trans (e.symm_apply_apply g)⟩) hC
  exact ⟨M, inferInstance, hcard.trans hindex, (Finite.card_le_of_embedding i).trans hcount⟩

/-- Compare any elementary abelian extension whose transitive projected
product has order coprime to the characteristic and the field-unit order. -/
theorem coprime_two_prime_projected_comparison_of_coprime_field_units
    {G E V A B : Type} [Group G] [Finite G] [Group E] [Finite E]
    [Group A] [Finite A] [Group B] [Finite B] [AddCommGroup V] [Finite V]
    {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (H : Subgroup E)
    (P : Subgroup G) (hc : p.Coprime (Nat.card P)) (hu : (Nat.card P).Coprime (p - 1))
    (ht : ∀ g : G, ∃ t ∈ P, ∃ x ∈ H.map S.rightHom, t * x = g)
    (hqr : q.Coprime r) (hA : IsPGroup q A) (hB : IsPGroup r B)
    (e : P ≃* A × B) (X : Subgroup A) (Z : Subgroup B)
    (hY : ((H.map S.rightHom).subgroupOf P).map e.toMonoidHom = X.prod Z)
    (hi : X.index = q ^ a) (hj : Z.index = r ^ b) :
    ∃ (M : Type) (_ : Group M), Nat.card M = H.index ∧
      Nat.card {U : Subgroup E // H ≤ U} ≤ Nat.card (Subgroup M) := by
  let F := ZMod p
  let Y := (H.map S.rightHom).subgroupOf P
  let L : Submodule F V := AddSubgroup.toZModSubmodule p (M := V) (H.comap S.inl).toAddSubgroup
  let d := Module.finrank F (V ⧸ L)
  by_cases hd₃ : d ≤ 3
  · exact coprime_two_prime_projected_comparison_of_low_rank S H P hc hu ht hqr hA hB e X Z hY hi hj hd₃
  by_cases hd₄ : d = 4
  · exact coprime_two_prime_projected_comparison_four S H P hc hu ht hqr hA hB e X Z hY hi hj hd₄
  obtain ⟨hT, _, i, _⟩ := two_prime_interval_model_preserves_character (K := F) hqr hA hB
    X Z hi hj (1 : A →* Fˣ) (1 : B →* Fˣ) (MonoidHom.one_comp _) (MonoidHom.one_comp _)
    (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  let T := Multiplicative (Fin a → ZMod q) × Multiplicative (Fin b → ZMod r)
  have heq : Y.index = (X.prod Z).index := (Subgroup.index_map_equiv Y e).symm.trans (congrArg Subgroup.index hY)
  let k : {J : Subgroup P // Y ≤ J} ↪ {J : Subgroup (A × B) // X.prod Z ≤ J} :=
    { toFun := fun J => ⟨e.mapSubgroup J.val, hY ▸ Subgroup.map_mono J.property⟩
      inj' := fun _ _ h => Subtype.ext (e.mapSubgroup.injective (congrArg Subtype.val h)) }
  have hd₅ : 5 ≤ d := by omega
  exact ⟨Multiplicative (V ⧸ L) × T, inferInstance,
    coprime_restricted_comparison_of_relative_dimension_ge_five S H P hc hu ht
      (heq.trans hT.symm) (Finite.card_le_of_embedding (k.trans i)) hd₅⟩

end LeftToSolve.MO242299
