import MixedCoprimePlaneAction

open scoped BigOperators
open Module

namespace LeftToSolve.MO242299

set_option maxHeartbeats 1300000 in
/-- Aggregate a model's active projection bounds with all coefficient
subspaces over inactive projections. -/
theorem coprime_split_model_card_ge_of_marked_projection_bounds {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G))
    (ρ : G →* V ≃ₗ[ZMod p] V) (P : Subgroup G → Prop) {n₀ : ℕ}
    (hsize : Nat.card (Submodule (ZMod p) V) ≤ n₀)
    (hinactive : ∀ J : Subgroup G, ¬ P J → ρ.comp J.subtype = 1)
    (hactive : ∀ (J : Subgroup G) (_ : P J)
      [Fintype {z : SplitIntervalCoordinates ⊥ ρ ⊥ // z.val.1 = J}],
      n₀ ≤ ∑ z : {z : SplitIntervalCoordinates ⊥ ρ ⊥ // z.val.1 = J},
        splitCoordinateMultiplicity ⊥ ρ ⊥ z.val) :
    let C₀ := Nat.card (Submodule (ZMod p) V)
    C₀ * Nat.card (Subgroup G) + (n₀ - C₀) *
      Nat.card {J : Subgroup G // P J} ≤
        Nat.card (Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) := by
  classical
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let C := SplitIntervalCoordinates (⊥ : Subgroup G) ρ (⊥ : Submodule F V)
  let h0 : ∀ g ∈ (⊥ : Subgroup G), ∀ v ∈ (⊥ : Submodule F V), ρ g v ∈ (⊥ : Submodule F V) :=
    fun g _ v hv => by
      have hv' : v = 0 := by simpa only [Submodule.mem_bot] using hv
      rw [hv', map_zero]
      exact Submodule.zero_mem _
  have hb : splitCoordinateSubgroup (⊥ : Subgroup G) ρ (⊥ : Submodule F V) h0 = (⊥ : Subgroup E) := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hl, hr⟩
      have hl' : Multiplicative.toAdd x.left = 0 := by simpa only [Submodule.mem_bot] using hl
      exact Subgroup.mem_bot.mpr (SemidirectProduct.ext (congrArg Multiplicative.ofAdd hl')
        (Subgroup.mem_bot.mp hr))
    · intro hx
      rw [Subgroup.mem_bot.mp hx]
      exact Subgroup.one_mem _
  let C₀ := Nat.card (Submodule F V)
  let n := n₀ - C₀
  let Z := {K : Subgroup E // splitCoordinateSubgroup (⊥ : Subgroup G) ρ (⊥ : Submodule F V) h0 ≤ K}
  let f (K : Z) := K.val.map SemidirectProduct.rightHom
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype (Submodule F V) := Fintype.ofFinite _
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let : Fintype {J : Subgroup G // P J} := Fintype.ofFinite _
  have hn : C₀ + n = n₀ := by
    change C₀ ≤ _ at hsize
    dsimp [n]
    omega
  have hbound (J : Subgroup G) :
      C₀ + (if P J then n else 0) ≤ Nat.card {K // f K = J} := by
    let T := {z : C // z.val.1 = J}
    let : Fintype T := Fintype.ofFinite _
    change _ ≤ Nat.card {K : Z // K.val.map SemidirectProduct.rightHom = J}
    rw [split_projection_fiber_card_eq_coordinate_sum_of_indices ⊥ ρ ⊥ h0
      (coprime_relative_index_cast_ne_zero hc ⊥) J]
    by_cases h : P J
    · rw [if_pos h, hn]
      exact hactive J h
    · rw [if_neg h, add_zero]
      have htriv := hinactive J h
      let g (D : Submodule F V) : T := ⟨⟨(J, D), bot_le, bot_le, by
        intro x hx v hv
        have he := DFunLike.congr_fun htriv (⟨x, hx⟩ : J)
        change ρ x = 1 at he
        rw [he]
        exact hv⟩, rfl⟩
      have hg : Function.Injective g := fun _ _ he => congrArg (fun z : T => z.val.val.2) he
      have hsum (D : Submodule F V) : splitCoordinateMultiplicity ⊥ ρ ⊥ (g D).val = 1 := by
        apply splitCoordinateMultiplicity_eq_one_of_quotient_action_eq_one
        apply (quotient_action_eq_one_iff_sub_mem (ρ.comp J.subtype) D _).mpr
        intro x v
        rw [htriv]
        change v - v ∈ D
        rw [sub_self]
        exact Submodule.zero_mem _
      calc
        _ = ∑ D : Submodule F V, splitCoordinateMultiplicity ⊥ ρ ⊥ (g D).val := by
          simp [hsum, C₀, Nat.card_eq_fintype_card]
        _ = ∑ z ∈ Finset.univ.image g, splitCoordinateMultiplicity ⊥ ρ ⊥ z.val := by
          rw [Finset.sum_image hg.injOn]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcE : Nat.card Z = Nat.card (Subgroup E) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv
      (p := fun K : Subgroup E => splitCoordinateSubgroup (⊥ : Subgroup G) ρ (⊥ : Submodule F V) h0 ≤ K)
      (fun K => by rw [hb]; exact bot_le))
  change C₀ * Nat.card (Subgroup G) + n * Nat.card {J : Subgroup G // P J} ≤ _
  rw [← hcE, ← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  calc
    _ = ∑ J : Subgroup G, (C₀ + if P J then n else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hI : Fintype.card {J : Subgroup G // P J} =
          (Finset.univ.filter (fun j : Subgroup G => P j)).card :=
        Fintype.card_subtype _
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hI, Nat.card_eq_fintype_card, Nat.cast_id]
      simp only [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun J _ => hbound J)

/-- For the scalar two-block model, an inactive projection realizes every
coefficient subspace and an active one realizes the weighted two-block count. -/
theorem coprime_scalar_plane_model_card_ge_of_active_projection_count {G K : Type*}
    [Group G] [Finite G] [Field K] [Finite K]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hc : p.Coprime (Nat.card G))
    (hK : Module.finrank (ZMod p) K = d) (χ : G →* Kˣ)
    (hsize : Nat.card (Submodule (ZMod p) (K × K)) ≤ p ^ (2 * d) + 1 + (p ^ d + 1) * p ^ d) :
    let V := K × K
    let C₀ := Nat.card (Submodule (ZMod p) V)
    let ρ := (extensionFieldUnitAction (ZMod p) K V).comp χ
    C₀ * Nat.card (Subgroup G) + (p ^ (2 * d) + 1 + (p ^ d + 1) * p ^ d - C₀) *
      Nat.card {J : Subgroup G // χ.comp J.subtype ≠ 1} ≤
        Nat.card (Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) := by
  refine coprime_split_model_card_ge_of_marked_projection_bounds hc _ (fun J => χ.comp J.subtype ≠ 1)
    hsize ?_ (fun J h _ => scalar_plane_active_projection_coordinate_sum_ge hK χ J h)
  intro J h
  have he := not_not.mp h
  apply MonoidHom.ext
  intro g
  change extensionFieldUnitAction (ZMod p) K (K × K) (χ g.val) = 1
  have hg : χ g.val = 1 := DFunLike.congr_fun he g
  rw [hg, map_one]

open Classical in
private theorem card_fixed_rank_mul_independent_frames_le {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {k : ℕ} (hk : k ≤ Module.finrank (ZMod p) V) :
    Nat.card {D : Submodule (ZMod p) V // Module.finrank (ZMod p) D = k} *
      (∏ i : Fin k, (p ^ k - p ^ i.val)) ≤
      ∏ i : Fin k, (p ^ Module.finrank (ZMod p) V - p ^ i.val) := by
  let F := ZMod p
  let I := {D : Submodule F V // Module.finrank F D = k}
  let T (D : I) := {v : Fin k → D.val // LinearIndependent F v}
  let T' := {v : Fin k → V // LinearIndependent F v}
  let f (z : Σ D : I, T D) : T' :=
    ⟨fun i => (z.2.val i).val, z.2.property.map' z.1.val.subtype (Submodule.ker_subtype _)⟩
  have hspan (D : I) (v : T D) :
      Submodule.span F (Set.range (fun i => (v.val i).val)) = D.val := by
    have hle : Submodule.span F (Set.range (fun i => (v.val i).val)) ≤ D.val :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (v.val i).property)
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [finrank_span_eq_card (f ⟨D, v⟩).property, Fintype.card_fin, D.property]
  have hf : Function.Injective f := by
    rintro ⟨D, v⟩ ⟨E, w⟩ h
    have he := congrArg Subtype.val h
    change (fun i => (v.val i).val) = (fun i => (w.val i).val) at he
    have hDE : D = E := Subtype.ext ((hspan D v).symm.trans ((congrArg
      (fun z : Fin k → V => Submodule.span F (Set.range z)) he).trans (hspan E w)))
    subst E
    have hvw : v = w := Subtype.ext (funext fun i => Subtype.ext (congrFun he i))
    subst w
    rfl
  let : Fintype I := Fintype.ofFinite _
  have hh (D : I) : Nat.card (T D) = ∏ i : Fin k, (p ^ k - p ^ i.val) := by
    change Nat.card {v : Fin k → D.val // LinearIndependent F v} = _
    rw [card_linearIndependent (show k ≤ Module.finrank F D.val from D.property.ge), D.property, ZMod.card]
  have hV : Nat.card T' = ∏ i : Fin k, (p ^ Module.finrank F V - p ^ i.val) := by
    change Nat.card {v : Fin k → V // LinearIndependent F v} = _
    rw [card_linearIndependent hk, ZMod.card]
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma, hV] at h
  simp only [hh] at h
  rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  exact h

private theorem low_rank_one_submodule_count_le {V : Type*}
    [AddCommGroup V] [Finite V] {p d n : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = d) (hd₁ : 1 ≤ d)
    (hn : p ^ d ≤ n * (p - 1) + 1) :
    Nat.card {D : Submodule (ZMod p) V // Module.finrank (ZMod p) D = 1} ≤ n := by
  have h := card_fixed_rank_mul_independent_frames_le (V := V) (p := p) (k := 1) (hd.symm ▸ hd₁)
  simp only [hd, Fin.prod_univ_one, Fin.val_zero, pow_zero, pow_one] at h
  have hp := (Fact.out : p.Prime).two_le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p - 1 by omega)
  exact h.trans (by omega)

/-- A single field block in relative dimension two or three has enough
active fiber weight to dominate its ordinary subspace count in large characteristic. -/
theorem card_submodule_finrank_low_le_field_weight {V : Type*}
    [AddCommGroup V] [Finite V] {p d : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = d)
    (h : (d = 2 ∧ 3 ≤ p) ∨ (d = 3 ∧ 5 ≤ p)) :
    Nat.card (Submodule (ZMod p) V) ≤ p ^ d + 1 := by
  classical
  let F := ZMod p
  let I (k : ℕ) := {D : Submodule F V // Module.finrank F D = k}
  let r (D : Submodule F V) : Fin (d + 1) :=
    ⟨Module.finrank F D, Nat.lt_succ_of_le ((Submodule.finrank_le D).trans_eq hd)⟩
  have hsum : Nat.card (Submodule F V) = ∑ k : Fin (d + 1), Nat.card (I k.val) := by
    let e (k : Fin (d + 1)) : {D : Submodule F V // r D = k} ≃ I k.val :=
      Equiv.subtypeEquivRight (fun _ => Fin.ext_iff)
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv r), Nat.card_sigma]
    exact Finset.sum_congr rfl (fun k _ => Nat.card_congr (e k))
  have h₀ : Nat.card (I 0) ≤ 1 := by
    simpa using Nat.card_le_card_of_injective (fun _ : I 0 => ()) (fun D E _ =>
      Subtype.ext ((Submodule.finrank_eq_zero.mp D.property).trans (Submodule.finrank_eq_zero.mp E.property).symm))
  have htop : Nat.card (I d) ≤ 1 := by
    simpa using Nat.card_le_card_of_injective (fun _ : I d => ()) (fun D E _ =>
      Subtype.ext ((Submodule.eq_top_of_finrank_eq (D.property.trans hd.symm)).trans
        (Submodule.eq_top_of_finrank_eq (E.property.trans hd.symm)).symm))
  rcases h with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · have hn : p ^ 2 ≤ (p + 1) * (p - 1) + 1 := by
      rw [Nat.mul_sub, mul_one]
      have h := Nat.le_mul_of_pos_right (p + 1) (by omega : 0 < p)
      have he : (p + 1) * p + 1 = p ^ 2 + (p + 1) := by ring
      omega
    have h₁ := low_rank_one_submodule_count_le hd (by decide : 1 ≤ 2) hn
    change Nat.card (I 1) ≤ _ at h₁
    rw [hsum]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
    have hpow : 3 * p ≤ p ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hp
    change Nat.card (I 0) + (Nat.card (I 1) + Nat.card (I 2)) ≤ _
    omega
  · have hn : p ^ 3 ≤ (p ^ 2 + p + 1) * (p - 1) + 1 := by
      rw [Nat.mul_sub, mul_one]
      have h := Nat.le_mul_of_pos_right (p ^ 2 + p + 1) (by omega : 0 < p)
      have he : (p ^ 2 + p + 1) * p + 1 = p ^ 3 + (p ^ 2 + p + 1) := by ring
      omega
    have h₁ := low_rank_one_submodule_count_le hd (by decide : 1 ≤ 3) hn
    change Nat.card (I 1) ≤ _ at h₁
    let : Finite (Module.Dual F V) := Finite.of_injective
      (fun f : Module.Dual F V => (f : V → F)) DFunLike.coe_injective
    let g (D : I 2) : {U : Submodule F (Module.Dual F V) // Module.finrank F U = 1} :=
      ⟨D.val.dualAnnihilator, by
        have h := Subspace.finrank_add_finrank_dualAnnihilator_eq D.val
        rw [D.property, hd] at h
        omega⟩
    have hg : Function.Injective g := fun _ _ he =>
      Subtype.ext (Subspace.dualAnnihilator_inj.mp (congrArg Subtype.val he))
    have hdual : Module.finrank F (Module.Dual F V) = 3 := (Subspace.dual_finrank_eq).trans hd
    have h₂ := (Nat.card_le_card_of_injective g hg).trans
      (low_rank_one_submodule_count_le hdual (by decide : 1 ≤ 3) hn)
    rw [hsum]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
    have hp₂ : 5 * p ≤ p ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hp
    have hp₃ : 5 * p ^ 2 ≤ p ^ 3 := by
      conv_rhs => rw [pow_succ']
      exact Nat.mul_le_mul_right _ hp
    change Nat.card (I 0) + (Nat.card (I 1) + (Nat.card (I 2) + Nat.card (I 3))) ≤ _
    omega

/-- In characteristic at least five the weighted scalar-plane count
dominates the ordinary number of four-dimensional coefficient subspaces. -/
theorem card_submodule_finrank_four_le_quadratic_weight {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hp : 5 ≤ p) (hd : Module.finrank (ZMod p) V = 4) :
    Nat.card (Submodule (ZMod p) V) ≤ p ^ 4 + 1 + (p ^ 2 + 1) * p ^ 2 := by
  classical
  let F := ZMod p
  let I (k : ℕ) := {D : Submodule F V // Module.finrank F D = k}
  let r (D : Submodule F V) : Fin 5 :=
    ⟨Module.finrank F D, Nat.lt_succ_of_le ((Submodule.finrank_le D).trans_eq hd)⟩
  have hsum : Nat.card (Submodule F V) = ∑ k : Fin 5, Nat.card (I k.val) := by
    let e (k : Fin 5) : {D : Submodule F V // r D = k} ≃ I k.val :=
      Equiv.subtypeEquivRight (fun _ => Fin.ext_iff)
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv r), Nat.card_sigma]
    exact Finset.sum_congr rfl (fun k _ => Nat.card_congr (e k))
  let x := p - 1
  let y := p ^ 2 - 1
  have hx : 0 < x := by dsimp [x]; omega
  have hy : 0 < y := by
    have := Nat.pow_le_pow_left hp 2
    dsimp [y]
    omega
  have h₁ : Nat.card (I 1) ≤ p ^ 3 + p ^ 2 + p + 1 := by
    have h := card_fixed_rank_mul_independent_frames_le (V := V) (p := p) (k := 1) (by rw [hd]; decide)
    simp only [hd, Fin.prod_univ_one, Fin.val_zero, pow_zero, pow_one] at h
    change Nat.card (I 1) * x ≤ p ^ 4 - 1 at h
    apply Nat.le_of_mul_le_mul_right _ hx
    refine h.trans_eq ?_
    have he := congrArg (fun q => (p ^ 3 + p ^ 2 + p + 1) * q) (Nat.sub_add_cancel (by omega : 1 ≤ p))
    have hh : (p ^ 3 + p ^ 2 + p + 1) * p = p ^ 4 + (p ^ 3 + p ^ 2 + p) := by ring
    rw [Nat.mul_add, mul_one, hh] at he
    change (p ^ 3 + p ^ 2 + p + 1) * x + _ = _ at he
    omega
  have h₂ : Nat.card (I 2) ≤ (p ^ 2 + 1) * (p ^ 2 + p + 1) := by
    have h := card_fixed_rank_mul_independent_frames_le (V := V) (p := p) (k := 2) (by rw [hd]; decide)
    simp only [hd, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
    change Nat.card (I 2) * (y * (p ^ 2 - p)) ≤ (p ^ 4 - 1) * (p ^ 4 - p) at h
    have ha : p ^ 2 - p = p * x := by rw [show x = p - 1 from rfl, Nat.mul_sub, mul_one, pow_two]
    have hb : p ^ 4 - 1 = (p ^ 2 + 1) * y := by
      have hh := Nat.sub_add_cancel (show 1 ≤ p ^ 2 by omega)
      have hm := congrArg (fun q => (p ^ 2 + 1) * q) hh
      rw [Nat.mul_add, mul_one, show (p ^ 2 + 1) * p ^ 2 = p ^ 4 + p ^ 2 by ring] at hm
      change (p ^ 2 + 1) * y + _ = _ at hm
      omega
    have hc : p ^ 4 - p = (p ^ 2 + p + 1) * (p * x) := by
      have hm := congrArg (fun q => (p ^ 2 + p + 1) * p * q)
        (Nat.sub_add_cancel (by omega : 1 ≤ p))
      rw [Nat.mul_add, mul_one, show (p ^ 2 + p + 1) * p * p =
        p ^ 4 + (p ^ 3 + p ^ 2) by ring, show (p ^ 2 + p + 1) * p = p ^ 3 + p ^ 2 + p by ring] at hm
      have he : (p ^ 2 + p + 1) * p * x + (p ^ 3 + p ^ 2 + p) = p ^ 4 + (p ^ 3 + p ^ 2)  := by
        simpa only [x, show (p ^ 2 + p + 1) * p = p ^ 3 + p ^ 2 + p by ring] using hm
      rw [← mul_assoc]
      omega
    rw [ha, hb, hc] at h
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hy (Nat.mul_pos (by omega : 0 < p) hx))
    exact h.trans_eq (by ac_rfl)
  let : Finite (Module.Dual F V) := Finite.of_injective
    (fun f : Module.Dual F V => (f : V → F)) DFunLike.coe_injective
  have h₃ : Nat.card (I 3) ≤ p ^ 3 + p ^ 2 + p + 1 := by
    let g (D : I 3) : {U : Submodule F (Module.Dual F V) // Module.finrank F U = 1} :=
      ⟨D.val.dualAnnihilator, by
        have h := Subspace.finrank_add_finrank_dualAnnihilator_eq D.val
        rw [D.property, hd] at h
        omega⟩
    have hg : Function.Injective g := fun _ _ he =>
      Subtype.ext (Subspace.dualAnnihilator_inj.mp (congrArg Subtype.val he))
    have hdual : Module.finrank F (Module.Dual F V) = 4 := (Subspace.dual_finrank_eq).trans hd
    have h := card_fixed_rank_mul_independent_frames_le (V := Module.Dual F V) (p := p) (k := 1)
      (by rw [hdual]; decide)
    change Module.finrank (ZMod p) (Module.Dual F V) = 4 at hdual
    simp only [hdual, Fin.prod_univ_one, Fin.val_zero, pow_zero, pow_one] at h
    apply Nat.le_of_mul_le_mul_right _ hx
    refine (Nat.mul_le_mul_right x (Nat.card_le_card_of_injective g hg)).trans ?_
    change _ ≤ (p ^ 3 + p ^ 2 + p + 1) * x
    have hm := congrArg (fun q => (p ^ 3 + p ^ 2 + p + 1) * q)
      (Nat.sub_add_cancel (by omega : 1 ≤ p))
    rw [Nat.mul_add, mul_one, show (p ^ 3 + p ^ 2 + p + 1) * p = p ^ 4 + (p ^ 3 + p ^ 2 + p) by ring] at hm
    change (p ^ 3 + p ^ 2 + p + 1) * x + _ = _ at hm
    exact h.trans (by omega)
  have h₀ : Nat.card (I 0) ≤ 1 := by
    simpa using Nat.card_le_card_of_injective (fun _ : I 0 => ()) (fun D E _ =>
      Subtype.ext ((Submodule.finrank_eq_zero.mp D.property).trans (Submodule.finrank_eq_zero.mp E.property).symm))
  have h₄ : Nat.card (I 4) ≤ 1 := by
    simpa using Nat.card_le_card_of_injective (fun _ : I 4 => ()) (fun D E _ =>
      Subtype.ext ((Submodule.eq_top_of_finrank_eq (D.property.trans hd.symm)).trans
        (Submodule.eq_top_of_finrank_eq (E.property.trans hd.symm)).symm))
  rw [hsum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
  have hpow₂ : 5 * p ≤ p ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hp
  have hpow₃ : 5 * p ^ 2 ≤ p ^ 3 := by
    conv_rhs => rw [pow_succ']
    exact Nat.mul_le_mul_right _ hp
  have hpow₄ : 5 * p ^ 3 ≤ p ^ 4 := by
    conv_rhs => rw [pow_succ']
    exact Nat.mul_le_mul_right _ hp
  have hbound : 3 * p ^ 2 + 3 * p + 4 ≤ 2 * p ^ 3 := by omega
  have hpoly : 2 + 2 * (p ^ 3 + p ^ 2 + p + 1) + (p ^ 2 + 1) * (p ^ 2 + p + 1) ≤
      p ^ 4 + 1 + (p ^ 2 + 1) * p ^ 2 := by
    nlinarith only [hbound, hpow₄]
  have hsum' : Nat.card (I 0) + Nat.card (I 1) + Nat.card (I 2) + Nat.card (I 3) + Nat.card (I 4) ≤
      2 + 2 * (p ^ 3 + p ^ 2 + p + 1) + (p ^ 2 + 1) * (p ^ 2 + p + 1) := by omega
  refine le_trans ?_ hpoly
  simpa only [add_assoc, Nat.zero_add, Nat.reduceAdd] using hsum'

set_option maxHeartbeats 1500000 in
/-- A quadratic scalar model bounds a dimension-four interval if its
projected subgroup count and its active count cover the source counts.
Only projections with more than two invariant planes use the supplement. -/
theorem split_coprime_comparison_four_of_quadratic_marks
    {G V T K : Type*} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] [Field K] [Finite K]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Algebra (ZMod p) K]
    (hc : p.Coprime (Nat.card G)) (hu : (Nat.card G).Coprime (p - 1))
    (hT : p.Coprime (Nat.card T)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g ∈ Y, ∀ v ∈ L, ρ g v ∈ L)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hK : Module.finrank (ZMod p) K = 2)
    (hi : Nat.card T = Y.index)
    (he : Nat.card {J : Subgroup G // Y ≤ J} ≤ Nat.card (Subgroup T))
    (χ : T →* Kˣ)
    (hmark :
      Nat.card {J : {J : Subgroup G // Y ≤ J} //
        let _ : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
        2 < saturatedMovingPlaneCount ρ L J.val} ≤
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1})
    (hp : 5 ≤ p) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let σ := (extensionFieldUnitAction (ZMod p) K (K × K)).comp χ
    let D := Multiplicative (K × K) ⋊[linearActionMulAut σ] T
    Nat.card D = B.index ∧ Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let σ := (extensionFieldUnitAction F K (K × K)).comp χ
  let D := Multiplicative (K × K) ⋊[linearActionMulAut σ] T
  let C := Nat.card (Submodule F Q)
  let R := p ^ 4 + 1 + (p ^ 2 + 1) * p ^ 2
  let P (J : Subgroup G) : Prop :=
    let _ : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    2 < saturatedMovingPlaneCount ρ L J
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hdK : Module.finrank F (K × K) = 4 := by rw [Module.finrank_prod, hK]
  have hsize := card_submodule_finrank_four_le_quadratic_weight hp hdK
  let e : Q ≃ₗ[F] (K × K) := LinearEquiv.ofFinrankEq _ _ (hd.trans hdK.symm)
  have hC : C = Nat.card (Submodule F (K × K)) :=
    Nat.card_congr (Submodule.orderIsoMapComap e).toEquiv
  have hCR : C ≤ R := hC.trans_le hsize
  have hsource := split_interval_card_le_of_marked_projection_bounds Y ρ L hL P C (R - C)
    (fun J => by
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
      let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
      let W := (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker
      let n := Module.finrank F W
      have hn : n ≤ 4 := by
        have hsurj := LinearMap.finrank_le_finrank_of_surjective (f := L.mapQ M LinearMap.id (le_invariantSpan _ _))
          (fun x => by obtain ⟨v, rfl⟩ := M.mkQ_surjective x; exact ⟨L.mkQ v, rfl⟩)
        exact ((Submodule.finrank_le W).trans hsurj).trans_eq hd
      by_cases hf : n = 4
      · have hdiv : Nat.card J ∣ Nat.card G :=
          (Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top)).trans (Subgroup.card_top (G := G)).dvd
        have huJ := hu.coprime_dvd_left hdiv
        by_cases hm : P J
        · rw [if_pos hm, Nat.add_sub_of_le hCR]
          exact split_coprime_projection_fiber_le_of_full_moving_rank_four hc Y J huJ ρ L hL hd hf
        · rw [if_neg hm, add_zero]
          exact split_coprime_projection_fiber_le_of_middle_moving_rank hc Y J huJ ρ L hL hd.ge
            (show 4 ≤ n ∧ n ≤ 6 by omega)
            (fun _ => Or.inr (Nat.le_of_not_gt hm))
      · have hs := split_coprime_projection_fiber_le_of_small_moving_space hc hu Y J ρ L hL hd.ge
          (show n ≤ 3 by omega)
        exact hs.trans (Nat.le_add_right _ _))
  have hmodel := coprime_scalar_plane_model_card_ge_of_active_projection_count hT hK χ hsize
  have hbound := hsource.trans (Nat.add_le_add (Nat.mul_le_mul_left C he) (Nat.mul_le_mul_left (R - C) hmark))
  change _ ≤ C * Nat.card (Subgroup T) + (R - C) * Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1}
    at hbound
  rw [hC] at hbound
  refine ⟨?_, hbound.trans hmodel⟩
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
  have hcard : Nat.card (K × K) = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [← Nat.card_congr e.toEquiv, Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
    rw [show Module.finrank F V - Module.finrank F L = Module.finrank F Q by omega]
  exact congrArg (· * Y.index) hcard

end LeftToSolve.MO242299
