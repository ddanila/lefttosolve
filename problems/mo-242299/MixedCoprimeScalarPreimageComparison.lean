import MixedCoprimeMarkedComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

set_option maxHeartbeats 1500000 in
/-- Reserve the full codimension weights for source projections in S.
A model with at least three times as many projections as the unmarked
budget can accommodate these heavier fibers. -/
theorem split_coprime_comparison_with_scalar_projection_weight_gap
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hp : 3 ≤ p) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (S : Subgroup G)
    (hf : ∀ J : Subgroup G, Y ≤ J → ¬ J ≤ S →
      ∃ g : J, ∀ c : ZMod p, Module.End.eigenspace
        (quotientModuleAction ρ L hL g.val).toLinearMap c ≠ ⊤)
    (hi : Nat.card T = Y.index)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T))
    (χ : T →* (ZMod p)ˣ) (u : ℕ)
    (hinside : Nat.card {J : {J : Subgroup G // Y ≤ J} // J.val ≤ S} ≤ u)
    (hunmarked : Nat.card {J : Subgroup T // χ.comp J.subtype = 1} ≤ u)
    (hgap : 3 * u ≤ Nat.card (Subgroup T)) :
    let F := ZMod p
    let Q := V ⧸ L
    let D := Multiplicative Q ⋊[linearActionMulAut ((extensionFieldUnitAction F F Q).comp χ)] T
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let D := Multiplicative Q ⋊[linearActionMulAut ((extensionFieldUnitAction F F Q).comp χ)] T
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let I := {J : Subgroup G // Y ≤ J}
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  let C := Nat.card (Submodule F Q)
  let R := ∑ W : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F W)
  have hrs : C ≤ R := by
    change Nat.card (Submodule F Q) ≤ _
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _ : Submodule F Q, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  let N := R / 2
  have hn : 2 * N ≤ R := by dsimp [N]; omega
  have hs : Nat.card {K : Subgroup E // B ≤ K} ≤ N * Nat.card I +
      (R - N) * Nat.card {J : I // J.val ≤ S} := by
    apply split_interval_card_le_of_marked_projection_bounds Y ρ L (fun g _ => hL g)
      (fun J => J ≤ S)
    intro J
    dsimp only
    by_cases hJ : J ≤ S
    · simp only [if_pos hJ]
      exact (coprime_projection_fiber_le_codimension_weights hc Y ρ L (fun g _ => hL g) J).trans
        (by omega : R ≤ N + (R - N))
    · simp only [if_neg hJ, add_zero]
      by_cases hYJ : Y ≤ J
      · obtain ⟨g, hg⟩ := hf J hYJ hJ
        have hh := twice_coprime_projection_fiber_le_of_nonscalar_element hp hc Y ρ L hL hd J g hg
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
        rwa [mul_comm]
      · have hempty : IsEmpty {K : {K : Subgroup E // B ≤ K} //
            K.val.map SemidirectProduct.rightHom = J} := ⟨fun K =>
          hYJ (K.property ▸ (splitIntervalCoordinates Y ρ L (fun g _ => hL g) K.val).property.1)⟩
        rw [Finite.card_eq_zero_iff.mpr hempty]
        exact Nat.zero_le _
  have hsum : Nat.card {J : Subgroup T // χ.comp J.subtype = 1} +
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} = Nat.card (Subgroup T) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun J : Subgroup T => χ.comp J.subtype = 1))
  have hm := coprime_scalar_model_lower_bound (V := Q)
    (hc.coprime_dvd_right (hi.symm ▸ Y.index_dvd_card)) χ
  have hcount : Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
    refine hs.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left N he) _).trans ?_)
    refine (three_space_weight_comparison_of_count_gap hn hrs hinside hgap).trans ?_
    have hactive : Nat.card (Subgroup T) - u ≤ Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} := by omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hactive) _).trans hm
  refine ⟨?_, hcount⟩
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    change Module.finrank F Q + Module.finrank F L = Module.finrank F V at hh
    omega
  have hB : B.index = p ^ (Module.finrank F V - Module.finrank F L) * Y.index := by
    rw [← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
      splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
      Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
      Subgroup.relIndex_top_right, htop, finrank_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hB]
  change Nat.card Q * Nat.card T = _
  rw [hQ, hi]

/-- Coprime group orders force every subgroup of the product to split. -/
theorem card_subgroups_prod_of_coprime_orders {A B : Type*}
    [Group A] [Group B] (hc : (Nat.card A).Coprime (Nat.card B)) :
    Nat.card (Subgroup (A × B)) = Nat.card (Subgroup A) * Nat.card (Subgroup B) := by
  have hA : Nat.card {J : Subgroup A // ⊥ ≤ J} = Nat.card (Subgroup A) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => bot_le))
  have hB : Nat.card {J : Subgroup B // ⊥ ≤ J} = Nat.card (Subgroup B) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => bot_le))
  have hAB : Nat.card {J : Subgroup (A × B) // ⊥ ≤ J} = Nat.card (Subgroup (A × B)) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => bot_le))
  have hh := coprime_product_interval_card (⊥ : Subgroup A) (⊥ : Subgroup B)
      (by rw [Subgroup.index_bot, Subgroup.index_bot]; exact hc)
  rwa [Subgroup.bot_prod_bot, hAB, hA, hB] at hh


/-- Count the product projections whose first factor lies inside a prescribed subgroup. -/
theorem card_product_projections_inside {A B : Type*} [Group A] [Group B]
    (X S : Subgroup A) (Z : Subgroup B) (hc : X.index.Coprime Z.index) :
    Nat.card {J : {J : Subgroup (A × B) // X.prod Z ≤ J} // J.val ≤ S.prod ⊤} =
      Nat.card {J : {J : Subgroup A // X ≤ J} // J.val ≤ S} *
        Nat.card {J : Subgroup B // Z ≤ J} := by
  let I := {J : {J : Subgroup A // X ≤ J} // J.val ≤ S}
  let K := {J : Subgroup B // Z ≤ J}
  let P := {J : {J : Subgroup (A × B) // X.prod Z ≤ J} // J.val ≤ S.prod ⊤}
  let f (z : I × K) : P := ⟨⟨z.1.val.val.prod z.2.val,
    fun _ h => ⟨z.1.val.property h.1, z.2.property h.2⟩⟩,
    fun _ h => ⟨z.1.property h.1, Subgroup.mem_top _⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      have hh := congrArg (fun x : P => x.val.val) he
      apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        ext t
        simpa only [f, Subgroup.mem_prod, Subgroup.one_mem, and_true] using
          SetLike.ext_iff.mp hh (t, (1 : B))
      · apply Subtype.ext
        ext t
        simpa only [f, Subgroup.mem_prod, Subgroup.one_mem, true_and] using
          SetLike.ext_iff.mp hh ((1 : A), t)
    · intro J
      obtain ⟨U, T, hU, hT, he⟩ := coprime_product_overgroup X Z hc J.val.property
      have hUS : U ≤ S := by
        intro x hx
        have h : (x, (1 : B)) ∈ J.val.val := he.symm ▸ (show (x, (1 : B)) ∈ U.prod T from ⟨hx, T.one_mem⟩)
        exact (J.property h).1
      exact ⟨(⟨⟨U, hU⟩, hUS⟩, ⟨T, hT⟩), Subtype.ext (Subtype.ext he.symm)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans (Nat.card_prod I K)

/-- A projection outside the first-factor scalar preimage contains
an element from the first factor whose action is nonscalar. -/
theorem exists_nonscalar_in_product_projection_outside_left_scalar_preimage
    {U T V : Type*} [Group U] [Group T] [AddCommGroup V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (X : Subgroup U) (Z : Subgroup T) (hco : X.index.Coprime Z.index)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 0 < Module.finrank (ZMod p) (V ⧸ L))
    (J : Subgroup (U × T)) (hJ : X.prod Z ≤ J)
    (hn : ¬ J ≤ ((extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T))).prod ⊤) :
    ∃ g : J, ∀ c : ZMod p, Module.End.eigenspace
      (quotientModuleAction ρ L hL g.val).toLinearMap c ≠ ⊤ := by
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let σ := extensionFieldUnitAction (ZMod p) (ZMod p) Q
  let S := σ.range.comap (β.comp (MonoidHom.inl U T))
  obtain ⟨U', T', _, _, rfl⟩ := coprime_product_overgroup X Z hco hJ
  have hu : ∃ g ∈ U', g ∉ S := by
    by_contra! h
    exact hn (fun x hx => ⟨h x.1 hx.1, Subgroup.mem_top x.2⟩)
  obtain ⟨g, hg, hns⟩ := hu
  refine ⟨⟨(g, 1), hg, T'.one_mem⟩, ?_⟩
  intro c he
  have hscalar (v : Q) : β (g, 1) v = c • v :=
    Module.End.mem_eigenspace_iff.mp (he.symm ▸ (Submodule.mem_top : v ∈ ⊤))
  have hc' : c ≠ 0 := by
    intro hz
    let : Nontrivial Q := Module.nontrivial_of_finrank_pos hd
    obtain ⟨v, hv⟩ := exists_ne (0 : Q)
    apply hv
    apply (β (g, 1)).injective
    rw [hscalar, hz, zero_smul, map_zero]
  apply hns
  refine ⟨Units.mk0 c hc', ?_⟩
  apply LinearEquiv.ext
  intro v
  exact (hscalar v).symm

/-- A proper first-factor scalar preimage confines the full-weight fibers
at mixed prime-power indices when the first exponent is at least three,
or at least two for an odd first prime. -/
theorem split_coprime_two_prime_power_comparison_of_proper_scalar_preimage
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ b)
    (hq : q ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (ha : 2 ≤ a ∨ (a = 1 ∧ 3 ≤ q))
    (hX : X ≤ (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)))
    (hs : (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)) ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let β := quotientModuleAction ρ L hL
  let A := Multiplicative (Fin a → ZMod q)
  let B := Multiplicative (ZMod q)
  let AB := Multiplicative (Fin (a + 1) → ZMod q)
  have hp : 3 ≤ p := by
    have hp₂ := (Fact.out : p.Prime).two_le
    have hq₂ := (Fact.out : q.Prime).two_le
    have hqle := Nat.le_of_dvd (show 0 < p - 1 by omega) hq
    omega
  have hco : X.index.Coprime Z.index := by
    rw [hi, hj]
    exact hqr.pow _ _
  let Q := V ⧸ L
  let σ := extensionFieldUnitAction (ZMod p) (ZMod p) Q
  let S := σ.range.comap (β.comp (MonoidHom.inl U T))
  have hf := exists_nonscalar_in_product_projection_outside_left_scalar_preimage
    X Z hco ρ L hL ((by decide : 0 < 5).trans_le hd)
  have hAB : Nat.card AB = q ^ (a + 1) := by
    change Nat.card (Fin (a + 1) → ZMod q) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card]
  have eAB : AB ≃* A × B := by
    let e : (Fin (a + 1) → ZMod q) ≃ₗ[ZMod q] ((Fin a → ZMod q) × ZMod q) :=
      LinearEquiv.ofFinrankEq _ _ (by
        rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
          Fintype.card_fin, Fintype.card_fin, Module.finrank_self])
    exact e.toAddEquiv.toMultiplicative.trans
      { toFun := fun x => (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
          Multiplicative.ofAdd (Multiplicative.toAdd x).2)
        invFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x.1, Multiplicative.toAdd x.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
  obtain ⟨W, _, hW, hcount⟩ := prime_power (Fact.out : r.Prime) Z hj
  let : Finite W := Nat.finite_of_card_ne_zero (hW.symm ▸ Z.index_ne_zero_of_finite)
  let M := (A × W) × B
  let e : AB × W ≃* M :=
    { toFun := fun x => (((eAB x.1).1, x.2), (eAB x.1).2)
      invFun := fun x => (eAB.symm (x.1.1, x.2), x.1.2)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_mul' := by
        intro x y
        change (((eAB (x.1 * y.1)).1, x.2 * y.2), (eAB (x.1 * y.1)).2) = _
        rw [map_mul]
        rfl }
  have hM : Nat.card M = (X.prod Z).index := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_prod, hAB, hW, Subgroup.index_prod, hi]
  have hcmp : Nat.card {J : Subgroup (U × T) // X.prod Z ≤ J} ≤ Nat.card (Subgroup M) := by
    rw [coprime_product_interval_card X Z hco, ← Nat.card_congr e.mapSubgroup.toEquiv]
    obtain ⟨i, _⟩ := prime_power_interval_rank_embedding X hi
    let k (x : Subgroup AB × Subgroup W) : Subgroup (AB × W) := x.1.prod x.2
    have hk : Function.Injective k := by
      intro x y he
      apply Prod.ext
      · ext t
        simpa only [k, Subgroup.mem_prod, Subgroup.one_mem, and_true] using
          SetLike.ext_iff.mp he (t, (1 : W))
      · ext t
        simpa only [k, Subgroup.mem_prod, Subgroup.one_mem, true_and] using
          SetLike.ext_iff.mp he ((1 : AB), t)
    exact (Nat.mul_le_mul (Finite.card_le_of_embedding i) hcount).trans
      ((Nat.card_prod (Subgroup AB) (Subgroup W)).symm.trans_le (Nat.card_le_card_of_injective k hk))
  have hq' : q ∣ Nat.card (ZMod p) - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card]; exact hq
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hq'
  let χ := ψ.comp (MonoidHom.snd (A × W) B)
  let D := Multiplicative (V ⧸ L) ⋊[linearActionMulAut
    ((extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).comp χ)] M
  have hA : Nat.card A = q ^ a := by
    change Nat.card (Fin a → ZMod q) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card]
  let u := Nat.card (Subgroup A) * Nat.card (Subgroup W)
  have hco₀ : (Nat.card A).Coprime (Nat.card W) := by
    rw [hA, hW, hj]
    exact hqr.pow _ _
  have hunmarked : Nat.card {J : Subgroup M // χ.comp J.subtype = 1} ≤ u :=
    (card_unmarked_product_character_le ψ hψ).trans_eq (card_subgroups_prod_of_coprime_orders hco₀)
  obtain ⟨d, _, hdS⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp
    (hi ▸ Subgroup.index_dvd_of_le hX)
  have hdpos : 1 ≤ d := by
    by_contra! h
    exact hs (Subgroup.index_eq_one.mp (by simpa [show d = 0 by omega] using hdS))
  have hqS : q ≤ S.index := by
    rw [hdS]
    simpa only [pow_one] using Nat.pow_le_pow_right (Fact.out : q.Prime).pos hdpos
  obtain ⟨c, _, hcS⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp
    (hi ▸ Subgroup.relIndex_dvd_index_of_le hX)
  have hca : c ≤ a := by
    have hh := Subgroup.relIndex_mul_index hX
    rw [hi, hcS] at hh
    have hh' := (Nat.mul_le_mul_left (q ^ c) hqS).trans_eq hh
    rw [← pow_succ] at hh'
    exact Nat.le_of_add_le_add_right ((pow_le_pow_iff_right₀ (Fact.out : q.Prime).one_lt).mp hh')
  have hinside : Nat.card {J : {J : Subgroup (U × T) // X.prod Z ≤ J} // J.val ≤ S.prod ⊤} ≤ u := by
    rw [card_product_projections_inside X S Z hco]
    exact Nat.mul_le_mul (card_projection_interval_inside_le_elementary X S hcS hca) hcount
  have hco₁ : (Nat.card AB).Coprime (Nat.card W) := by
    rw [hAB, hW, ← hi]
    exact hco
  have hsub (X : Type) [AddCommGroup X] [Module (ZMod q) X] :
      Nat.card (Subgroup (Multiplicative X)) = Nat.card (Submodule (ZMod q) X) :=
    Nat.card_congr (AddSubgroup.toSubgroup.toEquiv.symm.trans (AddSubgroup.toZModSubmodule q).toEquiv)
  have hgrow : 3 * Nat.card (Subgroup A) ≤ Nat.card (Subgroup AB) := by
    rw [Nat.card_congr eAB.mapSubgroup.toEquiv]
    let ew : Multiplicative ((Fin a → ZMod q) × ZMod q) ≃* A × B :=
      { toFun := fun x => (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
          Multiplicative.ofAdd (Multiplicative.toAdd x).2)
        invFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x.1, Multiplicative.toAdd x.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    rw [← Nat.card_congr ew.mapSubgroup.toEquiv, hsub, hsub]
    rcases ha with ha | ⟨ha, hq₃⟩
    · have hh := card_submodule_mul_prime_add_one_le_prod_field (V := Fin a → ZMod q) (p := q)
        (by rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
      rw [Nat.mul_comm] at hh
      exact (Nat.mul_le_mul_right _ (show 3 ≤ q + 1 from Nat.succ_le_succ (Fact.out : q.Prime).two_le)).trans hh
    · have h₁ : Module.finrank (ZMod q) (Fin a → ZMod q) = 1 := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ha]
      have h₂ : Module.finrank (ZMod q) ((Fin a → ZMod q) × ZMod q) = 2 := by
        rw [Module.finrank_prod, h₁, Module.finrank_self]
      have hu := card_submodule_le_two_of_finrank_le_one h₁.le
      have hm := prime_add_three_le_card_submodules_finrank_two h₂
      omega
  have hgap : 3 * u ≤ Nat.card (Subgroup M) := by
    rw [← Nat.card_congr e.mapSubgroup.toEquiv, card_subgroups_prod_of_coprime_orders hco₁]
    exact (Nat.mul_assoc 3 _ _).symm.trans_le (Nat.mul_le_mul_right _ hgrow)
  exact ⟨D, inferInstance, split_coprime_comparison_with_scalar_projection_weight_gap
    hc hp (X.prod Z) ρ L hL hd (S.prod ⊤) hf hM hcmp χ u hinside hunmarked hgap⟩


end LeftToSolve.MO242299
