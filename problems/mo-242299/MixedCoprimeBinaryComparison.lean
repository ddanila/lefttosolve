import MixedCoprimeScalarPreimageComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

set_option maxHeartbeats 1500000 in
/-- The gap permits different budgets for costly source projections and
unmarked model projections. -/
theorem split_coprime_comparison_with_projection_budgets
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L) (P : Subgroup G → Prop)
    (hf : ∀ J : Subgroup G, Y ≤ J → ¬ P J →
      let F := ZMod p
      let Q := V ⧸ L
      let _ : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
      let _ : Fintype (Submodule F Q) := Fintype.ofFinite _
      let R := ∑ W : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F W)
      let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        max (Nat.card (Submodule F Q)) (R / 2))
    (hi : Nat.card T = Y.index)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T))
    (χ : T →* (ZMod p)ˣ) (b u : ℕ)
    (hinside : Nat.card {J : {J : Subgroup G // Y ≤ J} // P J.val} ≤ b)
    (hunmarked : Nat.card {J : Subgroup T // χ.comp J.subtype = 1} ≤ u)
    (hgap : 2 * u + b ≤ Nat.card (Subgroup T)) :
    let F := ZMod p
    let Q := V ⧸ L
    let D := Multiplicative Q ⋊[linearActionMulAut ((extensionFieldUnitAction F F Q).comp χ)] T
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let D := Multiplicative Q ⋊[linearActionMulAut ((extensionFieldUnitAction F F Q).comp χ)] T
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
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
  let N := max C (R / 2)
  have hn : N ≤ R := max_le hrs (Nat.div_le_self R 2)
  have hs : Nat.card {K : Subgroup E // B ≤ K} ≤ N * Nat.card I +
      (R - N) * Nat.card {J : I // P J.val} := by
    apply split_interval_card_le_of_marked_projection_bounds Y ρ L hL
      P
    intro J
    dsimp only
    by_cases hJ : P J
    · simp only [if_pos hJ]
      exact (coprime_projection_fiber_le_codimension_weights hc Y ρ L hL J).trans
        (by omega : R ≤ N + (R - N))
    · simp only [if_neg hJ, add_zero]
      by_cases hYJ : Y ≤ J
      · exact hf J hYJ hJ
      · have hempty : IsEmpty {K : {K : Subgroup E // B ≤ K} //
            K.val.map SemidirectProduct.rightHom = J} := ⟨fun K =>
          hYJ (K.property ▸ (splitIntervalCoordinates Y ρ L hL K.val).property.1)⟩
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
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ hinside) _).trans ?_
    have hactive : Nat.card (Subgroup T) - u ≤ Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} := by omega
    let m := Nat.card (Subgroup T)
    have hcmp : N * m + (R - N) * b ≤ C * m + (R - C) * (m - u) := by
      by_cases hCN : C ≤ R / 2
      · have h₂ : 2 * N ≤ R := by
          dsimp [N]
          rw [max_eq_right hCN]
          omega
        have hweight : (R - C) * u ≤ (R - N) * (m - b) := calc
          _ ≤ R * u := Nat.mul_le_mul_right u (Nat.sub_le _ _)
          _ ≤ (2 * (R - N)) * u := Nat.mul_le_mul_right u (by omega)
          _ = (R - N) * (2 * u) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [m]; omega)
        have he₁ : N * m + (R - N) * b + (R - N) * (m - b) = R * m := by
          rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (show b ≤ m by dsimp [m]; omega),
            ← Nat.add_mul, Nat.add_sub_of_le hn]
        have he₂ : C * m + (R - C) * (m - u) + (R - C) * u = R * m := by
          rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel (show u ≤ m by dsimp [m]; omega),
            ← Nat.add_mul, Nat.add_sub_of_le hrs]
        omega
      · have hN : N = C := max_eq_left (Nat.le_of_not_ge hCN)
        rw [hN]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp [m]; omega)) _
    exact hcmp.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hactive) _).trans hm)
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

private theorem card_binary_weighted_projections {U T : Type*}
    [Group U] [Finite U] [Group T] [Finite T]
    (X S : Subgroup U) (Z : Subgroup T) (hi : X.index = 4) (hX : X ≤ S)
    (hs : S ≠ ⊤) (hco : X.index.Coprime Z.index) :
    Nat.card {J : {J : Subgroup (U × T) // X.prod Z ≤ J} //
      J.val ≤ S.prod ⊤ ∧ (S = X ∨ ¬ J.val ≤ X.prod ⊤)} ≤
      Nat.card {J : Subgroup T // Z ≤ J} := by
  let P (J : Subgroup (U × T)) : Prop :=
    J ≤ S.prod ⊤ ∧ (S = X ∨ ¬ J ≤ X.prod ⊤)
  let I := {J : Subgroup (U × T) // X.prod Z ≤ J}
  let H := {J : I // P J.val}
  let K := {J : Subgroup T // Z ≤ J}
  have hS (U' : Subgroup U) (hXU : X ≤ U') (hUS : U' ≤ S)
      (hb : S = X ∨ U' ≠ X) : U' = S := by
    rcases hb with rfl | hb
    · exact le_antisymm hUS hXU
    have hS₂ : 2 ≤ S.index := Subgroup.one_lt_index_of_ne_top hs
    have hu₂ : 2 ≤ X.relIndex U' := by
      have hh := Subgroup.relIndex_mul_index hXU
      rw [hi] at hh
      have hn : X.relIndex U' ≠ 0 := by intro h; rw [h, zero_mul] at hh; contradiction
      have hn₁ : X.relIndex U' ≠ 1 := fun h => hb (le_antisymm (Subgroup.relIndex_eq_one.mp h) hXU)
      omega
    have hrel : X.relIndex U' * U'.relIndex S = X.relIndex S := Subgroup.relIndex_mul_relIndex X U' S hXU hUS
    have hr : X.relIndex S * S.index = 4 := (Subgroup.relIndex_mul_index hX).trans hi
    have hupper : X.relIndex S ≤ 2 :=
      (Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hS₂).trans_eq hr) (by decide : 0 < 2))
    have hlow : 2 * U'.relIndex S ≤ 2 := (Nat.mul_le_mul_right _ hu₂).trans (hrel.trans_le hupper)
    have hpositive : U'.relIndex S ≠ 0 := Subgroup.index_ne_zero_of_finite
    exact le_antisymm hUS (Subgroup.relIndex_eq_one.mp (by omega))
  let j (J : H) : K := ⟨J.val.val.map (MonoidHom.snd U T), fun t ht =>
    Subgroup.mem_map.mpr ⟨(1, t), J.val.property ⟨X.one_mem, ht⟩, rfl⟩⟩
  have hjshape (J : H) : J.val.val = S.prod (j J).val := by
    obtain ⟨U', T', hU', hT', hJ⟩ := coprime_product_overgroup X Z hco J.val.property
    have hsub : J.val.val ≤ S.prod ⊤ := J.property.1
    have hUS : U' ≤ S := by
      intro x hx
      have hh : (x, (1 : T)) ∈ J.val.val := by rw [hJ]; exact ⟨hx, T'.one_mem⟩
      exact (hsub hh).1
    have hchoice : S = X ∨ U' ≠ X := by
      rcases J.property.2 with he | hn
      · exact Or.inl he
      · right
        intro he
        apply hn
        rw [hJ, he]
        exact fun _ hh => ⟨hh.1, Subgroup.mem_top _⟩
    have hU'S : U' = S := hS U' hU' hUS hchoice
    have hTj : (j J).val = T' := by
      change J.val.val.map (MonoidHom.snd U T) = T'
      rw [hJ]
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx.2
      · intro ht
        exact ⟨(1, t), ⟨U'.one_mem, ht⟩, rfl⟩
    rw [hJ, hU'S, hTj]
  exact Nat.card_le_card_of_injective j (fun J J' he => Subtype.ext (Subtype.ext
    ((hjshape J).trans ((congrArg (fun K : K => S.prod K.val) he).trans (hjshape J').symm))))

set_option maxHeartbeats 1500000 in
/-- In the binary index-four case, only one first projection needs the
full scalar weight if each second projection has a cheap unchanged-first
fiber or contains a nonscalar element. -/
theorem split_coprime_binary_index_four_comparison_of_cheap_second_fibers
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
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)) ≠ ⊤)
    (hsecond :
      (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
        ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)) = X ∨
      ∀ J : Subgroup T, Z ≤ J →
        (let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
         let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
         Nat.card {K : {K : Subgroup E // B ≤ K} //
           K.val.map SemidirectProduct.rightHom = X.prod J} ≤
             Nat.card (Submodule (ZMod p) (V ⧸ L))) ∨
        ∃ g ∈ J, ∀ c : ZMod p, Module.End.eigenspace
          (quotientModuleAction ρ L hL (1, g)).toLinearMap c ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let q := 2
  let a := 1
  let : Fact q.Prime := ⟨Nat.prime_two⟩
  have hi' : X.index = q ^ (a + 1) := hi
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
    exact hqr.pow 2 b
  let Q := V ⧸ L
  let σ := extensionFieldUnitAction (ZMod p) (ZMod p) Q
  let S := σ.range.comap (β.comp (MonoidHom.inl U T))
  have hf (J : Subgroup (U × T)) (hJ : X.prod Z ≤ J) (hn : ¬ J ≤ S.prod ⊤) :
      ∃ g : J, ∀ c : ZMod p, Module.End.eigenspace (β g.val).toLinearMap c ≠ ⊤ := by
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
      let : Nontrivial Q := Module.nontrivial_of_finrank_pos ((by decide : 0 < 5).trans_le hd)
      obtain ⟨v, hv⟩ := exists_ne (0 : Q)
      apply hv
      apply (β (g, 1)).injective
      rw [hscalar, hz, zero_smul, map_zero]
    apply hns
    refine ⟨Units.mk0 c hc', ?_⟩
    apply LinearEquiv.ext
    intro v
    exact (hscalar v).symm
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
    rw [← Nat.card_congr e.toEquiv, Nat.card_prod, hAB, hW, Subgroup.index_prod, hi']
  have hcmp : Nat.card {J : Subgroup (U × T) // X.prod Z ≤ J} ≤ Nat.card (Subgroup M) := by
    rw [coprime_product_interval_card X Z hco, ← Nat.card_congr e.mapSubgroup.toEquiv]
    obtain ⟨i, _⟩ := prime_power_interval_rank_embedding X hi'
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
  have hA : Nat.card A = 2 := by
    change Nat.card (Fin 1 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card, pow_one]
  let u := 2 * Nat.card (Subgroup W)
  let v := Nat.card (Subgroup W)
  have hco₀ : (Nat.card A).Coprime (Nat.card W) := by
    rw [hA, hW, hj]
    exact hqr.pow_right _
  have hsub (X : Type) [AddCommGroup X] [Module (ZMod q) X] :
      Nat.card (Subgroup (Multiplicative X)) = Nat.card (Submodule (ZMod q) X) :=
    Nat.card_congr (AddSubgroup.toSubgroup.toEquiv.symm.trans (AddSubgroup.toZModSubmodule q).toEquiv)
  have hup : Nat.card (Subgroup A) ≤ 2 := by
    rw [hsub]
    apply card_submodule_le_two_of_finrank_le_one
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hunmarked : Nat.card {J : Subgroup M // χ.comp J.subtype = 1} ≤ u :=
    (card_unmarked_product_character_le ψ hψ).trans
      ((card_subgroups_prod_of_coprime_orders hco₀).trans_le (Nat.mul_le_mul_right _ hup))
  have hco₁ : (Nat.card AB).Coprime (Nat.card W) := by
    rw [hAB, hW, ← hi']
    exact hco
  have h5 : 5 ≤ Nat.card (Subgroup AB) := by
    rw [hsub]
    exact prime_add_three_le_card_submodules_finrank_two (p := 2)
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have hgap : 2 * u + v ≤ Nat.card (Subgroup M) := by
    rw [← Nat.card_congr e.mapSubgroup.toEquiv, card_subgroups_prod_of_coprime_orders hco₁]
    have h := Nat.mul_le_mul_right (Nat.card (Subgroup W)) h5
    dsimp [u, v]
    omega
  let P (J : Subgroup (U × T)) : Prop :=
    J ≤ S.prod ⊤ ∧ (S = X ∨ ¬ J ≤ X.prod ⊤)
  have hinside : Nat.card {J : {J : Subgroup (U × T) // X.prod Z ≤ J} // P J.val} ≤ v :=
    (card_binary_weighted_projections X S Z hi hX hs hco).trans hcount
  let Q := V ⧸ L
  let F := ZMod p
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  let C := Nat.card (Submodule F Q)
  let R := ∑ W : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F W)
  let Y := X.prod Z
  let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
  let D₀ := splitCoordinateSubgroup Y ρ L (fun k _ => hL k)
  let φ (J : Subgroup (U × T)) :=
    Nat.card {K : {K : Subgroup E // D₀ ≤ K} // K.val.map SemidirectProduct.rightHom = J}
  have hcheap (J : Subgroup (U × T)) (hJ : Y ≤ J) (hn : ¬ P J) : φ J ≤ max C (R / 2) := by
    have half (g : J) (hg : ∀ c : ZMod p, Module.End.eigenspace (β g.val).toLinearMap c ≠ ⊤) :
        φ J ≤ max C (R / 2) := by
      have h := twice_coprime_projection_fiber_le_of_nonscalar_element hp hc Y ρ L hL hd J g hg
      exact ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by simpa only [Nat.mul_comm] using h)).trans
        (le_max_right _ _)
    by_cases hJS : J ≤ S.prod ⊤
    · have hJX : J ≤ X.prod ⊤ := by
        by_contra h
        exact hn ⟨hJS, Or.inr h⟩
      rcases hsecond with he | hsec
      · exact (hn ⟨hJS, Or.inl he⟩).elim
      · obtain ⟨A', W', hA', hW', hprod⟩ := coprime_product_overgroup X Z hco hJ
        have hAX : A' = X := le_antisymm
          (fun x hx => (hJX (hprod.symm ▸
            (show (x, (1 : T)) ∈ A'.prod W' from ⟨hx, W'.one_mem⟩))).1) hA'
        rw [hAX] at hprod
        rcases hsec W' hW' with hφ | ⟨g, hg, hns⟩
        · rw [hprod]
          exact hφ.trans (le_max_left _ _)
        · exact half ⟨(1, g), hprod.symm ▸ (show (1, g) ∈ X.prod W' from ⟨X.one_mem, hg⟩)⟩ hns
    · obtain ⟨g, hg⟩ := hf J hJ hJS
      exact half g hg
  exact ⟨D, inferInstance, split_coprime_comparison_with_projection_budgets
    hc Y ρ L (fun k _ => hL k) P hcheap hM hcmp χ v u hinside hunmarked hgap⟩


set_option maxHeartbeats 1500000 in
/-- In the binary index-four case, only one first projection needs the
full scalar weight if the scalar preimage equals the bottom, or if each
second projection acts trivially or contains a nonscalar element. -/
theorem split_coprime_binary_index_four_comparison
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
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)) ≠ ⊤)
    (hsecond :
      (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
        ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)) = X ∨
      ∀ J : Subgroup T, Z ≤ J →
        (∀ g ∈ J, quotientModuleAction ρ L hL (1, g) = 1) ∨
        ∃ g ∈ J, ∀ c : ZMod p, Module.End.eigenspace
          (quotientModuleAction ρ L hL (1, g)).toLinearMap c ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  apply split_coprime_binary_index_four_comparison_of_cheap_second_fibers hc hqr X Z hi hj hq ρ L hL hd hX hs
  rcases hsecond with he | hsec
  · exact Or.inl he
  · right
    intro J hJ
    exact (hsec J hJ).imp_left
      (split_coprime_product_fiber_le_of_trivial_second_action hc X Z J ρ L hL)

/-- The second-factor condition follows from coprimality with the field-unit order. -/
theorem split_coprime_binary_index_four_comparison_of_second_order_coprime_to_units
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
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)) ≠ ⊤)
    (ht : (Nat.card T).Coprime (p - 1)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let Q := V ⧸ L
  let β := (quotientModuleAction ρ L hL).comp (MonoidHom.inr U T)
  have hpos : 0 < Module.finrank (ZMod p) (V ⧸ L) := by omega
  let : Nontrivial Q := Module.nontrivial_of_finrank_pos hpos
  apply split_coprime_binary_index_four_comparison hc hqr X Z hi hj hq ρ L hL hd hX hs
  right
  intro J _
  by_cases h : ∀ g ∈ J, β g = 1
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨g, hg, hne⟩ := h
    exact ⟨g, hg, fun c he => hne (scalar_action_eq_one_of_coprime_unit_order ht β g c he)⟩

end LeftToSolve.MO242299
