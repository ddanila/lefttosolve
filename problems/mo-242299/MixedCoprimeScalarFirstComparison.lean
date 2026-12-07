import MixedCoprimeScalarAxesComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

set_option maxHeartbeats 1500000 in
/-- Each second-factor projection is bounded by the same scalar first
model when the first factor acts by a character and the second prime
does not divide the field-unit order. -/
theorem split_coprime_two_prime_power_comparison_of_scalar_first
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (hU : IsPGroup q U)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ b)
    (hq : q ∣ p - 1) (hr : ¬ r ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (χ : U →* (ZMod p)ˣ)
    (hχ : (quotientModuleAction ρ L hL).comp (MonoidHom.inl U T) =
      (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).comp χ) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let Y := X.prod Z
  let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
  let B := splitCoordinateSubgroup Y ρ L (fun k _ => hL k)
  let τ := quotientModuleAction ρ L hL
  let η := extensionFieldUnitAction F F Q
  let β := τ.comp (MonoidHom.inr U T)
  let I := {J : Subgroup U // X ≤ J}
  let K := {J : Subgroup T // Z ≤ J}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  let : Fintype K := Fintype.ofFinite _
  let : Fintype {J : Subgroup (U × T) // X.prod Z ≤ J} := Fintype.ofFinite _
  let C := Nat.card (Submodule F Q)
  let R := ∑ W : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F W)
  let φ (J : Subgroup (U × T)) :=
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J}
  have hp : 3 ≤ p := by
    have hp₂ := (Fact.out : p.Prime).two_le
    have hq₂ := (Fact.out : q.Prime).two_le
    have hqle := Nat.le_of_dvd (show 0 < p - 1 by omega) hq
    omega
  have hco : X.index.Coprime Z.index := by
    rw [hi, hj]
    exact hqr.pow _ _
  have hrs : C ≤ R := by
    change Nat.card (Submodule F Q) ≤ _
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _ : Submodule F Q, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  have hpos : 0 < Module.finrank F Q := (by decide : 0 < 5).trans_le hd
  let : Nontrivial Q := Module.nontrivial_of_finrank_pos hpos
  have hact (u : U) (t : T) : τ (u, t) = η (χ u) * β t := by
    have hu : τ (u, 1) = η (χ u) := DFunLike.congr_fun hχ u
    have h₀ : (u, t) = (u, 1) * (1, t) := Prod.ext (mul_one _).symm (one_mul _).symm
    conv_lhs => rw [h₀, map_mul, hu]
    rfl
  by_cases hX : χ.comp X.subtype = 1
  swap
  · have hs : ∃ x : X, χ x.val ≠ 1 := by
      by_contra! h
      exact hX (MonoidHom.ext h)
    obtain ⟨x, hx⟩ := hs
    let y : Y := ⟨(x.val, 1), x.property, Z.one_mem⟩
    have h₀ : ((χ x.val : Fˣ) : F) ≠ 1 := fun h => hx (Units.ext h)
    have hscalar (v : Q) : τ y.val v = (χ x.val : F) • v := DFunLike.congr_fun (DFunLike.congr_fun hχ x.val) v
    obtain ⟨M, _, hM, hcount⟩ := coprime_product_comparison X Z hco
      (prime_power (Fact.out : q.Prime) X hi) (prime_power (Fact.out : r.Prime) Z hj)
    let : Finite M := Nat.finite_of_card_ne_zero (hM.symm ▸ Y.index_ne_zero_of_finite)
    exact ⟨Multiplicative Q × M, inferInstance,
      split_total_comparison_of_uniform_projection_bounds Y ρ L (fun k _ => hL k) hM.symm hcount
        (fun J => split_coprime_projection_fiber_le_of_nontrivial_bottom_scalar hc Y J ρ L hL y
          (χ x.val : F) h₀ hscalar)⟩
  let A := Multiplicative ((Fin a → ZMod q) × ZMod q)
  let A₀ := Multiplicative (Fin a → ZMod q)
  have hA : Nat.card A = q ^ (a + 1) := by
    change Nat.card ((Fin a → ZMod q) × ZMod q) = _
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card, pow_succ]
  let : IsCyclic Fˣ := inferInstance
  have hq' : q ∣ Nat.card (ZMod p) - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card]; exact hq
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hq'
  let pr : A →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let α := ψ.comp pr
  obtain ⟨e, he⟩ := prime_power_interval_embedding_preserves_cyclic_mark
    hU X hi χ hX ψ (fun _ => hψ)
  let D := Multiplicative Q ⋊[linearActionMulAut (η.comp α)] A
  let : Finite D := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let M := Nat.card (Subgroup A)
  let N := Nat.card {J : Subgroup A // α.comp J.subtype ≠ 1}
  let W := C * M + (R - C) * N
  have hM : Nat.card I ≤ M := Finite.card_le_of_embedding e
  have hmark : Nat.card {J : I // χ.comp J.val.subtype ≠ 1} ≤ N := by
    let i (J : {J : I // χ.comp J.val.subtype ≠ 1}) : {K : Subgroup A // α.comp K.subtype ≠ 1} :=
      ⟨e J.val, he J.val J.property⟩
    exact Nat.card_le_card_of_injective i (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
  have hN : M ≤ 2 * N := by
    have hz := card_inactive_last_coordinate_projections_le (A := Fin a → ZMod q) ψ hψ
    have ha := card_unmarked_subgroups_le_card_active_projections (b := a) ψ hψ
    have hsum : Nat.card {J : Subgroup A // α.comp J.subtype = 1} + N = M := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl (fun J : Subgroup A => α.comp J.subtype = 1))
    change Nat.card {J : Subgroup A // α.comp J.subtype = 1} ≤ Nat.card (Subgroup A₀) at hz
    change Nat.card (Subgroup A₀) ≤ N at ha
    omega
  have hhalf : (R / 2) * M ≤ W := by
    have h₁ := Nat.mul_le_mul_right M (show 2 * (R / 2) ≤ 2 * C + (R - C) by omega)
    have h₂ := Nat.mul_le_mul_left (R - C) hN
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at h₁
    rw [← Nat.mul_assoc, Nat.mul_comm (R - C) 2, Nat.mul_assoc] at h₂
    have h := h₁.trans (Nat.add_le_add_left h₂ _)
    rw [← Nat.mul_add] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)
  have hgeneral (J : Subgroup (U × T)) : φ J ≤ R :=
    coprime_projection_fiber_le_codimension_weights hc Y ρ L (fun k _ => hL k) J
  have hslices (J : K) : (∑ A' : I, φ (A'.val.prod J.val)) ≤ W := by
    rcases scalar_or_nonscalar_on_prime_power_overgroup Z J.val J.property hj hr β with h | h | h
    · have hbound (A' : I) : φ (A'.val.prod J.val) ≤
          C + (if χ.comp A'.val.subtype ≠ 1 then R - C else 0) := by
        by_cases he : χ.comp A'.val.subtype = 1
        · rw [if_neg (not_not.mpr he), add_zero]
          let P := A'.val.prod J.val
          have hτ : τ.comp P.subtype = 1 := by
            apply MonoidHom.ext
            intro g
            change τ (g.val.1, g.val.2) = 1
            rw [hact, h _ g.property.2,
              show χ g.val.1 = 1 from DFunLike.congr_fun he (⟨g.val.1, g.property.1⟩ : A'.val),
              map_one, one_mul]
          let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = P} := Fintype.ofFinite _
          change φ P ≤ C
          unfold φ
          rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L (fun k _ => hL k)
            (coprime_relative_index_cast_ne_zero hc Y) P]
          exact split_inactive_projection_coordinate_sum_le Y ρ L P
            ((saturatedProjectionAction_eq_one_iff_of_invariant ρ L hL P).mpr hτ)
        · rw [if_pos he, Nat.add_sub_of_le hrs]
          exact hgeneral _
      refine (Finset.sum_le_sum fun A' _ => hbound A').trans ?_
      have he : (∑ A' : I, (C + (if χ.comp A'.val.subtype ≠ 1 then R - C else 0))) =
          C * Nat.card I + (R - C) * Nat.card {J : I // χ.comp J.val.subtype ≠ 1} := by
        let : Fintype {J : I // χ.comp J.val.subtype ≠ 1} := Fintype.ofFinite _
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hi' := Fintype.card_subtype (fun J : I => χ.comp J.val.subtype ≠ 1)
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hi', Nat.card_eq_fintype_card,
          Nat.cast_id, Nat.mul_comm]
      rw [he]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hM) (Nat.mul_le_mul_left _ hmark)
    · obtain ⟨g, hg, c, hc₀, hscalar⟩ := h
      have hbound (A' : I) : φ (A'.val.prod J.val) ≤ C :=
        split_coprime_projection_fiber_le_of_nontrivial_bottom_scalar hc Y _ ρ L hL
          ⟨(1, g), X.one_mem, hg⟩ c hc₀ hscalar
      refine (Finset.sum_le_sum fun A' _ => hbound A').trans ?_
      have hh := Nat.mul_le_mul_left C hM
      exact (by simpa [C, Nat.card_eq_fintype_card (α := I), Nat.mul_comm] using hh : _ ≤ C * M).trans
        (Nat.le_add_right _ _)
    · obtain ⟨g, hg, hn⟩ := h
      have hbound (A' : I) : φ (A'.val.prod J.val) ≤ R / 2 := by
        let P := A'.val.prod J.val
        let t : P := ⟨(1, g), A'.val.one_mem, hg⟩
        have h := twice_coprime_projection_fiber_le_of_nonscalar_element hp hc Y ρ L hL hd P t hn
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by simpa only [Nat.mul_comm] using h)
      refine (Finset.sum_le_sum fun A' _ => hbound A').trans ?_
      have hh := Nat.mul_le_mul_left (R / 2) hM
      exact (by simpa [Nat.card_eq_fintype_card (α := I), Nat.mul_comm] using hh : _ ≤ (R / 2) * M).trans hhalf
  have hs : Nat.card {K : Subgroup E // B ≤ K} ≤ W * Nat.card K := by
    let i := (Equiv.prodComm K I).trans (coprime_product_interval_equiv X Z hco)
    refine (split_interval_card_le_sum_of_projection_weights Y ρ L (fun k _ => hL k)
      (fun J => φ J.val) (fun _ => le_rfl)).trans ?_
    rw [← Equiv.sum_comp i (fun J => φ J.val), Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : K, W := Finset.sum_le_sum (fun J _ => hslices J)
      _ = _ := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]
  obtain ⟨T₀, _, hT₀, hcount⟩ := prime_power (Fact.out : r.Prime) Z hj
  let : Finite T₀ := Nat.finite_of_card_ne_zero (hT₀.symm ▸ Z.index_ne_zero_of_finite)
  have hpq : p.Coprime q := by
    have ht : X.index ∣ Nat.card (U × T) := X.index_dvd_card.trans
      (by rw [Nat.card_prod]; exact Nat.dvd_mul_right _ _)
    rw [hi] at ht
    exact hc.coprime_dvd_right ((by simp [pow_succ] : q ∣ q ^ (a + 1)).trans ht)
  have hm : W ≤ Nat.card (Subgroup D) := coprime_scalar_model_lower_bound (V := Q)
    (hA.symm ▸ hpq.pow_right _) α
  have hcount' : Nat.card (Subgroup D) * Nat.card (Subgroup T₀) ≤ Nat.card (Subgroup (D × T₀)) := by
    let i (x : Subgroup D × Subgroup T₀) := x.1.prod x.2
    have hinj : Function.Injective i := by
      intro x y he
      apply Prod.ext
      · ext t
        simpa only [i, Subgroup.mem_prod, Subgroup.one_mem, and_true] using
          SetLike.ext_iff.mp he (t, (1 : T₀))
      · ext t
        simpa only [i, Subgroup.mem_prod, Subgroup.one_mem, true_and] using
          SetLike.ext_iff.mp he ((1 : D), t)
    exact (Nat.card_prod (Subgroup D) (Subgroup T₀)).symm.trans_le (Nat.card_le_card_of_injective i hinj)
  refine ⟨D × T₀, inferInstance, ?_, hs.trans ((Nat.mul_le_mul hm hcount).trans hcount')⟩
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
  change Nat.card (D × T₀) = B.index
  rw [Nat.card_prod, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hB]
  change (Nat.card Q * Nat.card A) * Nat.card T₀ = _
  rw [hQ, hA, hT₀, Nat.mul_assoc]
  change _ = _ * (X.prod Z).index
  rw [Subgroup.index_prod, hi]

/-- A transitive first Sylow subgroup lets the scalar-first comparison
apply to an arbitrary finite ambient first factor. -/
theorem split_coprime_two_prime_power_comparison_of_scalar_first_image
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ b)
    (hq : q ∣ p - 1) (hr : ¬ r ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hχ : ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)).range ≤
      (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let P : Sylow q U := Classical.choice inferInstance
  let U' := (P : Subgroup U)
  let X' := X.subgroupOf U'
  let Q := V ⧸ L
  let : Nontrivial Q := Module.nontrivial_of_finrank_pos ((by decide : 0 < 5).trans_le hd)
  let f := U'.subtype.prodMap (MonoidHom.id T)
  have hf : Function.Injective f := fun _ _ he =>
    Prod.ext (Subtype.ext (congrArg (fun z : U × T => z.1) he))
      (congrArg (fun z : U × T => z.2) he)
  have hdiv : Nat.card U' ∣ Nat.card U :=
    (Subgroup.card_dvd_of_le (show U' ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := U)).dvd
  have hc' : p.Coprime (Nat.card (U' × T)) := by
    apply hc.coprime_dvd_right
    rw [Nat.card_prod, Nat.card_prod]
    exact Nat.mul_dvd_mul hdiv dvd_rfl
  have htrans (g : U × T) : ∃ t : U' × T, ∃ y ∈ X.prod Z, f t * y = g := by
    obtain ⟨u, hu, x, hx, he⟩ := sylow_transitive X hi P g.1
    exact ⟨(⟨u, hu⟩, g.2), (x, 1), ⟨hx, Z.one_mem⟩, Prod.ext he (mul_one _)⟩
  have hX' : X'.index = q ^ (a + 1) :=
    (restrict_index X U' (sylow_transitive X hi P)).trans hi
  have hL' (g : U' × T) : ∀ v ∈ L, (ρ.comp f) g v ∈ L := hL (f g)
  have hχ' : ((quotientModuleAction (ρ.comp f) L hL').comp (MonoidHom.inl U' T)).range ≤
      (extensionFieldUnitAction (ZMod p) (ZMod p) Q).range := by
    rintro x ⟨g, rfl⟩
    exact hχ ⟨g.val, rfl⟩
  obtain ⟨χ, hχ⟩ := exists_unit_character_of_scalar_linear_action _ hχ'
  apply lift_split_comparison_of_transitive_projection (X.prod Z) ρ L (fun k _ => hL k) f hf htrans
  exact split_coprime_two_prime_power_comparison_of_scalar_first
    hc' hqr P.isPGroup' X' Z hX' hj hq hr (ρ.comp f) L hL' hd χ hχ

end LeftToSolve.MO242299
