import MixedCoprimeNonscalarComparison

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

/-- Subgroups on which the second-factor character is trivial inject into
the subgroup lattice of the first factor. -/
theorem card_unmarked_product_character_le {A B C : Type*}
    [Group A] [Finite A] [Group B] [Finite B] [Group C]
    (ψ : B →* C) (hψ : Function.Injective ψ) :
    Nat.card {J : Subgroup (A × B) // (ψ.comp (MonoidHom.snd A B)).comp J.subtype = 1} ≤
      Nat.card (Subgroup A) := by
  let χ := ψ.comp (MonoidHom.snd A B)
  let P (J : Subgroup (A × B)) : Prop := χ.comp J.subtype = 1
  let I := {J : Subgroup (A × B) // P J}
  have hsnd (J : I) (x : A × B) (hx : x ∈ J.val) : x.2 = 1 := by
    apply hψ
    have hh := DFunLike.congr_fun J.property (⟨x, hx⟩ : J.val)
    change ψ x.2 = 1 at hh
    exact hh.trans ψ.map_one.symm
  let m (J : I) := J.val.map (MonoidHom.fst A B)
  have hm : Function.Injective m := by
    intro J L he
    apply Subtype.ext
    apply SetLike.ext
    intro x
    constructor
    · intro hx
      have hh : x.1 ∈ m L := he ▸ Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hh
      have hxy : y = x := Prod.ext hyx ((hsnd L y hy).trans (hsnd J x hx).symm)
      exact hxy ▸ hy
    · intro hx
      have hh : x.1 ∈ m J := he.symm ▸ Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hh
      have hxy : y = x := Prod.ext hyx ((hsnd J y hy).trans (hsnd L x hx).symm)
      exact hxy ▸ hy
  exact Nat.card_le_card_of_injective m hm

/-- At least half the subgroups of a product are marked by a faithful
character of its nontrivial second factor. -/
theorem card_subgroups_le_twice_active_of_product_character {A B C : Type*}
    [Group A] [Finite A] [Group B] [Finite B] [Nontrivial B] [Group C]
    (ψ : B →* C) (hψ : Function.Injective ψ) :
    Nat.card (Subgroup (A × B)) ≤
      2 * Nat.card {J : Subgroup (A × B) // (ψ.comp (MonoidHom.snd A B)).comp J.subtype ≠ 1} := by
  classical
  let χ := ψ.comp (MonoidHom.snd A B)
  let P (J : Subgroup (A × B)) : Prop := χ.comp J.subtype = 1
  let I := {J : Subgroup (A × B) // P J}
  let K := {J : Subgroup (A × B) // ¬ P J}
  let : Fintype (Subgroup (A × B)) := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  let : Fintype K := Fintype.ofFinite _
  obtain ⟨b, hb⟩ := exists_ne (1 : B)
  let f (J : Subgroup A) : K := ⟨J.prod ⊤, by
    intro h
    apply hb
    apply hψ
    have hh := DFunLike.congr_fun h (⟨(1, b), ⟨J.one_mem, Subgroup.mem_top b⟩⟩ : J.prod ⊤)
    change ψ b = 1 at hh
    exact hh.trans ψ.map_one.symm⟩
  have hf : Function.Injective f := by
    intro J L he
    ext x
    simpa only [f, Subgroup.mem_prod, Subgroup.one_mem, and_true] using
      SetLike.ext_iff.mp (congrArg Subtype.val he) (x, (1 : B))
  have hcount := (card_unmarked_product_character_le (A := A) ψ hψ).trans (Nat.card_le_card_of_injective f hf)
  rw [Nat.card_eq_fintype_card (α := I), Nat.card_eq_fintype_card (α := K)] at hcount
  change Nat.card (Subgroup (A × B)) ≤ 2 * Nat.card K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := K)]
  have he := Fintype.card_subtype_compl P
  change Fintype.card K = Fintype.card (Subgroup (A × B)) - Fintype.card I at he
  have hle : Fintype.card I ≤ Fintype.card (Subgroup (A × B)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  omega

set_option maxHeartbeats 1500000 in
/-- If every projected overgroup acts trivially or contains a nonscalar
element, a comparison with at least half its projections marked suffices. -/
theorem split_coprime_comparison_of_trivial_or_nonscalar_projections
    {G V T : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (hp : 3 ≤ p) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hf : ∀ J : Subgroup G, Y ≤ J →
      (quotientModuleAction ρ L hL).comp J.subtype = 1 ∨
      ∃ g : J, ∀ c : ZMod p, Module.End.eigenspace
        (quotientModuleAction ρ L hL g.val).toLinearMap c ≠ ⊤)
    (hi : Nat.card T = Y.index)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T))
    (χ : T →* (ZMod p)ˣ)
    (hmark : Nat.card (Subgroup T) ≤ 2 * Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1}) :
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
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  let C := Nat.card (Submodule F Q)
  let R := ∑ W : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F W)
  let n := Nat.card (Subgroup T)
  let a := Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1}
  have hrs : C ≤ R := by
    change Nat.card (Submodule F Q) ≤ _
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _ : Submodule F Q, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  have hb (J : I) : Nat.card {K : {K : Subgroup E // B ≤ K} //
      K.val.map SemidirectProduct.rightHom = J.val} ≤ (C + R) / 2 := by
    rcases hf J.val J.property with h | ⟨g, hg⟩
    · have hJ : saturatedProjectionAction ρ L J.val = 1 :=
        (saturatedProjectionAction_eq_one_iff_of_invariant ρ L hL J.val).mpr h
      let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J.val} := Fintype.ofFinite _
      rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L (fun g _ => hL g)
        (coprime_relative_index_cast_ne_zero hc Y) J.val]
      exact (split_inactive_projection_coordinate_sum_le Y ρ L J.val hJ).trans (show C ≤ _ by omega)
    · have hh : 2 * Nat.card {K : {K : Subgroup E // B ≤ K} //
          K.val.map SemidirectProduct.rightHom = J.val} ≤ R :=
        twice_coprime_projection_fiber_le_of_nonscalar_element hp hc Y ρ L hL hd J.val g hg
      omega
  have hs := split_interval_card_le_sum_of_projection_weights Y ρ L (fun g _ => hL g)
    (fun _ => (C + R) / 2) hb
  have hS : Nat.card {K : Subgroup E // B ≤ K} ≤ ((C + R) / 2) * n := by
    refine hs.trans ?_
    simpa [Nat.card_eq_fintype_card (α := I), Nat.mul_comm] using Nat.mul_le_mul_left ((C + R) / 2) he
  have hM : C * n + (R - C) * a ≤ Nat.card (Subgroup D) :=
    coprime_scalar_model_lower_bound (V := Q) (hc.coprime_dvd_right (hi.symm ▸ Y.index_dvd_card)) χ
  have hcompare : ((C + R) / 2) * n ≤ C * n + (R - C) * a := by
    have h₁ := Nat.mul_le_mul_right n (show 2 * ((C + R) / 2) ≤ 2 * C + (R - C) by omega)
    have h₂ := Nat.mul_le_mul_left (R - C) hmark
    change (R - C) * n ≤ (R - C) * (2 * a) at h₂
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at h₁
    rw [← Nat.mul_assoc, Nat.mul_comm (R - C) 2, Nat.mul_assoc] at h₂
    have h := h₁.trans (Nat.add_le_add_left h₂ _)
    rw [← Nat.mul_add] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)
  refine ⟨?_, hS.trans (hcompare.trans hM)⟩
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

/-- For two coprime prime-power factor indices, the half-marked scalar
comparison applies if each projection acts trivially or contains a nonscalar element. -/
theorem split_coprime_two_prime_power_comparison_of_trivial_or_nonscalar_projections
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ b)
    (hq : q ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hf : ∀ J : Subgroup (U × T), X.prod Z ≤ J →
      (quotientModuleAction ρ L hL).comp J.subtype = 1 ∨
      ∃ g : J, ∀ c : ZMod p, Module.End.eigenspace
        (quotientModuleAction ρ L hL g.val).toLinearMap c ≠ ⊤) :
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
  exact ⟨D, inferInstance, split_coprime_comparison_of_trivial_or_nonscalar_projections
    hc hp (X.prod Z) ρ L hL hd hf hM hcmp χ (card_subgroups_le_twice_active_of_product_character ψ hψ)⟩

/-- For two coprime prime-power factor indices, the half-marked scalar
comparison applies if the action on each projected factor is either
trivial or contains a nonscalar element. -/
theorem split_coprime_two_prime_power_comparison_of_trivial_or_nonscalar_actions
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r a b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q ^ (a + 1)) (hj : Z.index = r ^ b)
    (hq : q ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hU : ∀ J : Subgroup U, X ≤ J →
      (∀ g ∈ J, quotientModuleAction ρ L hL (g, 1) = 1) ∨
      ∃ g ∈ J, ∀ c : ZMod p, Module.End.eigenspace
        (quotientModuleAction ρ L hL (g, 1)).toLinearMap c ≠ ⊤)
    (hT : ∀ J : Subgroup T, Z ≤ J →
      (∀ g ∈ J, quotientModuleAction ρ L hL (1, g) = 1) ∨
      ∃ g ∈ J, ∀ c : ZMod p, Module.End.eigenspace
        (quotientModuleAction ρ L hL (1, g)).toLinearMap c ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let β := quotientModuleAction ρ L hL
  have hco : X.index.Coprime Z.index := by
    rw [hi, hj]
    exact hqr.pow _ _
  apply split_coprime_two_prime_power_comparison_of_trivial_or_nonscalar_projections
    hc hqr X Z hi hj hq ρ L hL hd
  intro J hJ
  obtain ⟨U', T', hU', hT', rfl⟩ := coprime_product_overgroup X Z hco hJ
  rcases hU U' hU' with htrivU | ⟨g, hg, hns⟩
  · rcases hT T' hT' with htrivT | ⟨g, hg, hns⟩
    · left
      apply MonoidHom.ext
      intro x
      change β x.val = 1
      have hx : x.val = (x.val.1, 1) * (1, x.val.2) := Prod.ext (mul_one _).symm (one_mul _).symm
      rw [hx, map_mul, htrivU _ x.property.1, htrivT _ x.property.2, one_mul]
    · exact Or.inr ⟨⟨(1, g), U'.one_mem, hg⟩, hns⟩
  · exact Or.inr ⟨⟨(g, 1), hg, T'.one_mem⟩, hns⟩

end LeftToSolve.MO242299
