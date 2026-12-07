import MixedCoprimeFourRankComparison

open Module

namespace LeftToSolve.MO242299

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
  rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L hL
    (coprime_relative_index_cast_ne_zero hc Y) J]
  apply split_inactive_projection_coordinate_sum_le
  have hsum := (isCompl_fixed_averaging_kernel (⊤ : Subgroup J) τ (top_card_cast_ne_zero_of_coprime hcJ)).sup_eq_top
  change linear_fixed_submodule (⊤ : Subgroup J) τ ⊔ W = ⊤ at hsum
  rw [hW, sup_bot_eq] at hsum
  apply MonoidHom.ext
  intro g
  apply LinearEquiv.ext
  intro v
  exact (show v ∈ linear_fixed_submodule (⊤ : Subgroup J) τ from
    hsum.symm ▸ (Submodule.mem_top : v ∈ ⊤)) g (Subgroup.mem_top g)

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

end LeftToSolve.MO242299
