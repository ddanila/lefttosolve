import MixedCoprimeBinaryComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

/-- For factors of coprime orders, the inactive projections for a product
character are determined by the inactive projections on the two factors. -/
theorem card_unmarked_coprod_character_le {A B C : Type*}
    [Group A] [Finite A] [Group B] [Finite B] [CommGroup C]
    (hc : (Nat.card A).Coprime (Nat.card B)) (α : A →* C) (β : B →* C) :
    Nat.card {J : Subgroup (A × B) // (α.coprod β).comp J.subtype = 1} ≤
      Nat.card {J : Subgroup A // α.comp J.subtype = 1} *
        Nat.card {J : Subgroup B // β.comp J.subtype = 1} := by
  let I := {J : Subgroup (A × B) // (α.coprod β).comp J.subtype = 1}
  let U := {J : Subgroup A // α.comp J.subtype = 1}
  let W := {J : Subgroup B // β.comp J.subtype = 1}
  have hsplit (J : I) : ∃ J₁ : U, ∃ J₂ : W, J.val = J₁.val.prod J₂.val := by
    have hb : (⊥ : Subgroup A).prod (⊥ : Subgroup B) ≤ J.val := by
      rw [Subgroup.bot_prod_bot]
      exact bot_le
    obtain ⟨J₁, J₂, _, _, hJ⟩ := coprime_product_overgroup (⊥ : Subgroup A) (⊥ : Subgroup B)
      (by rw [Subgroup.index_bot, Subgroup.index_bot]; exact hc) hb
    have hα : α.comp J₁.subtype = 1 := by
      apply MonoidHom.ext
      intro x
      let g : J.val := ⟨(x.val, 1), hJ.ge (show (x.val, (1 : B)) ∈ J₁.prod J₂ from
        ⟨x.property, J₂.one_mem⟩)⟩
      have h := DFunLike.congr_fun J.property g
      change α x.val * β 1 = 1 at h
      simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, MonoidHom.one_apply, map_one, mul_one] using h
    have hβ : β.comp J₂.subtype = 1 := by
      apply MonoidHom.ext
      intro x
      let g : J.val := ⟨(1, x.val), hJ.ge (show ((1 : A), x.val) ∈ J₁.prod J₂ from
        ⟨J₁.one_mem, x.property⟩)⟩
      have h := DFunLike.congr_fun J.property g
      change α 1 * β x.val = 1 at h
      simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, MonoidHom.one_apply, map_one, one_mul] using h
    exact ⟨⟨J₁, hα⟩, ⟨J₂, hβ⟩, hJ⟩
  classical
  choose f g h using hsplit
  have hf : Function.Injective (fun J : I => (f J, g J)) := by
    intro J K he
    have h' := congrArg (fun z : U × W => z.1.val.prod z.2.val) he
    exact Subtype.ext ((h J).trans (h'.trans (h K).symm))
  exact (Nat.card_le_card_of_injective _ hf).trans_eq (Nat.card_prod U W)

private noncomputable def split_elementary_last_coordinate (q a : ℕ) [Fact q.Prime] :
    Multiplicative (Fin (a + 1) → ZMod q) ≃* Multiplicative ((Fin a → ZMod q) × ZMod q) := by
  let e : (Fin (a + 1) → ZMod q) ≃ₗ[ZMod q] ((Fin a → ZMod q) × ZMod q) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Fintype.card_fin, Module.finrank_self])
  exact e.toAddEquiv.toMultiplicative

set_option maxHeartbeats 1500000 in
/-- A second scalar axis resolves the binary index-four budget with an
unrestricted second action when the second index is a positive power
of a prime dividing the field-unit order. -/
theorem split_coprime_binary_index_four_comparison_of_two_scalar_units
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p r b : ℕ} [Fact p.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : (2 : ℕ).Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = 4) (hj : Z.index = r ^ (b + 1))
    (hq : 2 ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hX : X ≤ (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)))
    (hs : (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      ((quotientModuleAction ρ L hL).comp (MonoidHom.inl U T)) ≠ ⊤)
    (hr : r ∣ p - 1) :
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
  have hp : 3 ≤ p := by
    have hp₂ := (Fact.out : p.Prime).two_le
    have hq₂ := (Fact.out : q.Prime).two_le
    have hqle := Nat.le_of_dvd (show 0 < p - 1 by omega) hq
    omega
  have hco : X.index.Coprime Z.index := by
    rw [hi, hj]
    exact hqr.pow 2 (b + 1)
  let Q := V ⧸ L
  let σ := extensionFieldUnitAction (ZMod p) (ZMod p) Q
  let S := σ.range.comap (β.comp (MonoidHom.inl U T))
  have hf := exists_nonscalar_in_product_projection_outside_left_scalar_preimage
    X Z hco ρ L hL ((by decide : 0 < 5).trans_le hd)
  let A := Multiplicative ((Fin 1 → ZMod 2) × ZMod 2)
  let W := Multiplicative ((Fin b → ZMod r) × ZMod r)
  let M := A × W
  let eA := split_elementary_last_coordinate 2 1
  let eW := split_elementary_last_coordinate r b
  have hA : Nat.card A = 4 := by
    change Nat.card (((Fin 1 → ZMod 2) × ZMod 2)) = 4
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card]
    rfl
  have hW : Nat.card W = r ^ (b + 1) := by
    change Nat.card (((Fin b → ZMod r) × ZMod r)) = _
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod r), ZMod.card, pow_succ]
  have hcoM : (Nat.card A).Coprime (Nat.card W) := by
    rw [hA, hW]
    exact hqr.pow 2 (b + 1)
  have hM : Nat.card M = (X.prod Z).index := by
    change Nat.card (A × W) = _
    rw [Nat.card_prod, hA, hW, Subgroup.index_prod, hi, hj]
  have hcmp : Nat.card {J : Subgroup (U × T) // X.prod Z ≤ J} ≤ Nat.card (Subgroup M) := by
    rw [coprime_product_interval_card X Z hco, card_subgroups_prod_of_coprime_orders hcoM]
    obtain ⟨iA, _⟩ := prime_power_interval_rank_embedding X hi'
    obtain ⟨iW, _⟩ := prime_power_interval_rank_embedding Z hj
    exact Nat.mul_le_mul ((Finite.card_le_of_embedding iA).trans_eq
      (Nat.card_congr eA.mapSubgroup.toEquiv)) ((Finite.card_le_of_embedding iW).trans_eq
      (Nat.card_congr eW.mapSubgroup.toEquiv))
  have hq' : 2 ∣ Nat.card (ZMod p) - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card]; exact hq
  have hr' : r ∣ Nat.card (ZMod p) - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card]; exact hr
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hq'
  obtain ⟨ξ, hξ⟩ := exists_injective_prime_character_into_field_units hr'
  let prA : A →* Multiplicative (ZMod 2) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let prW : W →* Multiplicative (ZMod r) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let χ := (ψ.comp prA).coprod (ξ.comp prW)
  let D := Multiplicative Q ⋊[linearActionMulAut
    ((extensionFieldUnitAction (ZMod p) (ZMod p) Q).comp χ)] M
  let A₀ := Multiplicative (Fin 1 → ZMod 2)
  let W₀ := Multiplicative (Fin b → ZMod r)
  let u := 2 * Nat.card (Subgroup W₀)
  let v := 2 * Nat.card (Subgroup W)
  have hsub {q : ℕ} [Fact q.Prime] (X : Type) [AddCommGroup X] [Module (ZMod q) X] :
      Nat.card (Subgroup (Multiplicative X)) = Nat.card (Submodule (ZMod q) X) :=
    Nat.card_congr (AddSubgroup.toSubgroup.toEquiv.symm.trans (AddSubgroup.toZModSubmodule q).toEquiv)
  have hA₀ : Nat.card (Subgroup A₀) ≤ 2 := by
    rw [hsub (q := 2)]
    apply card_submodule_le_two_of_finrank_le_one
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hunmarked : Nat.card {J : Subgroup M // χ.comp J.subtype = 1} ≤ u :=
    (card_unmarked_coprod_character_le hcoM _ _).trans (Nat.mul_le_mul
      ((card_inactive_last_coordinate_projections_le (A := Fin 1 → ZMod 2) ψ hψ).trans hA₀)
      (card_inactive_last_coordinate_projections_le (A := Fin b → ZMod r) ξ hξ))
  have hrel : X.relIndex S ∣ 4 := hi ▸ Subgroup.relIndex_dvd_index_of_le hX
  have hrel₂ : X.relIndex S ≤ 2 := by
    have hh := (Subgroup.relIndex_mul_index hX).trans hi
    have hS₂ : 2 ≤ S.index := Subgroup.one_lt_index_of_ne_top hs
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hS₂).trans_eq hh) (by decide : 0 < 2)
  obtain ⟨c, _, hcS⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show X.relIndex S ∣ 2 ^ 2 from hrel)
  have hc₁ : c ≤ 1 := by
    rw [hcS] at hrel₂
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (hrel₂.trans_eq (pow_one 2).symm)
  have hinside : Nat.card {J : {J : Subgroup (U × T) // X.prod Z ≤ J} // J.val ≤ S.prod ⊤} ≤ v := by
    rw [card_product_projections_inside X S Z hco]
    have h₁ := (card_projection_interval_inside_le_elementary X S hcS hc₁).trans hA₀
    obtain ⟨i, _⟩ := prime_power_interval_rank_embedding Z hj
    have h₂ := (Finite.card_le_of_embedding i).trans_eq (Nat.card_congr eW.mapSubgroup.toEquiv)
    exact Nat.mul_le_mul h₁ h₂
  have hA₅ : 5 ≤ Nat.card (Subgroup A) := by
    rw [hsub (q := 2)]
    exact prime_add_three_le_card_submodules_finrank_two (p := 2)
      (by rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_self])
  have hW₂ : 2 * Nat.card (Subgroup W₀) ≤ Nat.card (Subgroup W) := by
    rw [hsub (q := r), hsub (q := r)]
    let n := Nat.card (Submodule (ZMod r) (Fin b → ZMod r))
    have hg := card_submodule_prod_prime_field_growth (V := Fin b → ZMod r) (p := r)
    have hpos : 1 ≤ n := Finite.card_pos
    have hmul := Nat.mul_le_mul_left (r - 1) hpos
    rw [mul_one] at hmul
    change (r + 1) * n + 1 ≤ _ at hg
    have he : (r + 1) * n = 2 * n + (r - 1) * n := by
      rw [← Nat.add_mul]
      congr 1
      have := (Fact.out : r.Prime).two_le
      omega
    rw [he] at hg
    have hp₂ := (Fact.out : r.Prime).two_le
    change 2 * n ≤ _
    omega
  have hgap : 2 * u + v ≤ Nat.card (Subgroup M) := by
    rw [card_subgroups_prod_of_coprime_orders hcoM]
    have hh := Nat.mul_le_mul_right (Nat.card (Subgroup W)) hA₅
    dsimp [u, v]
    omega
  let Y := X.prod Z
  let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
  let D₀ := splitCoordinateSubgroup Y ρ L (fun k _ => hL k)
  let φ (J : Subgroup (U × T)) :=
    Nat.card {K : {K : Subgroup E // D₀ ≤ K} // K.val.map SemidirectProduct.rightHom = J}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype (Submodule (ZMod p) Q) := Fintype.ofFinite _
  let C := Nat.card (Submodule (ZMod p) Q)
  let R := ∑ W : Submodule (ZMod p) Q, p ^ (Module.finrank (ZMod p) Q - Module.finrank (ZMod p) W)
  have hcheap (J : Subgroup (U × T)) (hJ : Y ≤ J) (hn : ¬ J ≤ S.prod ⊤) :
      φ J ≤ max C (R / 2) := by
    obtain ⟨g, hg⟩ := hf J hJ hn
    have h := twice_coprime_projection_fiber_le_of_nonscalar_element hp hc Y ρ L hL hd J g hg
    exact ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by simpa only [Nat.mul_comm] using h)).trans
      (le_max_right _ _)
  exact ⟨D, inferInstance, split_coprime_comparison_with_projection_budgets hc Y ρ L
    (fun k _ => hL k) (fun J => J ≤ S.prod ⊤) hcheap hM hcmp χ v u hinside hunmarked hgap⟩

end LeftToSolve.MO242299
