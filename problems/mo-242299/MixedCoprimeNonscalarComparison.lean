import MixedCoprimeScalarModel

open scoped BigOperators
open Module Polynomial

namespace LeftToSolve.MO242299

/-- A nonscalar action of a coprime group element has squarefree minimal polynomial of degree at least two. -/
theorem squarefree_minpoly_and_degree_of_coprime_nonscalar_action
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card G)) (ρ : G →* V ≃ₗ[ZMod p] V) (g : G)
    (hd : 0 < Module.finrank (ZMod p) V)
    (hn : ∀ c : ZMod p, Module.End.eigenspace (ρ g).toLinearMap c ≠ ⊤) :
    Squarefree (minpoly (ZMod p) (ρ g).toLinearMap) ∧
      2 ≤ (minpoly (ZMod p) (ρ g).toLinearMap).natDegree := by
  let F := ZMod p
  let T : Module.End F V := (ρ g).toLinearMap
  let n := orderOf g
  let : Nontrivial V := Module.nontrivial_of_finrank_pos hd
  let μ : G →* Module.End F V :=
    { toFun := fun h => (ρ h).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b => by rw [map_mul]; rfl }
  have hn0 : (n : F) ≠ 0 := by
    intro hz
    have hpn := (ZMod.natCast_eq_zero_iff n p).mp hz
    have hcop := hc.coprime_dvd_right (orderOf_dvd_natCard g)
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hcop) hpn
  have hpow : T ^ n = 1 := by
    change μ g ^ orderOf g = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hzero : aeval T (X ^ n - C (1 : F)) = 0 := by simp [hpow]
  have hsq := ((Polynomial.separable_X_pow_sub_C (1 : F) hn0 one_ne_zero).squarefree).squarefree_of_dvd
    (minpoly.dvd F T hzero)
  refine ⟨hsq, ?_⟩
  let M := minpoly F T
  have hI : IsIntegral F T := IsIntegral.of_finite F T
  have hpos : 0 < M.natDegree := minpoly.natDegree_pos hI
  by_contra! h
  change M.natDegree < 2 at h
  have hd1 : M.natDegree = 1 := by omega
  have hm : M = X + C (M.coeff 0) := (minpoly.monic hI).eq_X_add_C hd1
  have hz : aeval T M = 0 := minpoly.aeval F T
  rw [hm, map_add, aeval_X, aeval_C] at hz
  have hT : T = (-M.coeff 0) • LinearMap.id := by
    have hh : T + M.coeff 0 • (LinearMap.id : Module.End F V) = 0 := hz
    rw [add_eq_zero_iff_eq_neg] at hh
    simpa only [neg_smul] using hh
  apply hn (-M.coeff 0)
  apply top_unique
  intro v _
  apply Module.End.mem_eigenspace_iff.mpr
  change T v = _
  rw [hT]
  rfl

set_option maxHeartbeats 1500000 in
/-- One nonscalar element bounds the whole projection fiber by half the scalar weight. -/
theorem twice_coprime_projection_fiber_le_of_nonscalar_element
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hc : p.Coprime (Nat.card G)) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L)) (J : Subgroup G) (g : J)
    (hn : ∀ c : ZMod p, Module.End.eigenspace
      (quotientModuleAction ρ L hL g.val).toLinearMap c ≠ ⊤)
    [Fintype (Submodule (ZMod p) (V ⧸ L))] :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    2 * Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      ∑ D : Submodule (ZMod p) (V ⧸ L),
        p ^ (Module.finrank (ZMod p) (V ⧸ L) - Module.finrank (ZMod p) D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let U := (β g.val).toLinearMap
  let I := {D : Submodule F Q // ∀ v ∈ D, U v ∈ D}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype T := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  obtain ⟨f, hf, hw⟩ := exists_weighted_coefficient_coordinate_embedding Y ρ L J
  have hstable (z : T) : ∀ v ∈ f z, U v ∈ f z := by
    intro v hv
    rw [(hw z).1] at hv ⊢
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_map.mpr ⟨ρ g.val u, z.val.property.2.2 g.val (z.property.symm ▸ g.property) u hu, rfl⟩
  let t (z : T) : I := ⟨f z, hstable z⟩
  have ht : Function.Injective t := fun _ _ h => hf (congrArg Subtype.val h)
  let weight (D : I) := p ^ (Module.finrank F Q - Module.finrank F D.val)
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L (fun g _ => hL g)
    (coprime_relative_index_cast_ne_zero hc Y) J]
  have hb : (∑ z : T, splitCoordinateMultiplicity Y ρ L z.val) ≤ ∑ D : I, weight D := by
    calc
      _ ≤ ∑ z : T, weight (t z) := Finset.sum_le_sum (fun z _ => (hw z).2)
      _ = ∑ D ∈ Finset.univ.image t, weight D := (Finset.sum_image ht.injOn).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  obtain ⟨hSq, hDeg⟩ := squarefree_minpoly_and_degree_of_coprime_nonscalar_action
    hc β g.val ((by decide : 0 < 5).trans_le hd) hn
  exact (Nat.mul_le_mul_left 2 hb).trans
    (twice_sum_invariant_codimension_weights_le_of_squarefree_minpoly hp hd U hSq hDeg)

private theorem prime_index_interval_eq_bottom_or_top {G : Type*} [Group G] [Finite G]
    {q : ℕ} [Fact q.Prime] (X J : Subgroup G) (hi : X.index = q) (hX : X ≤ J) :
    J = X ∨ J = ⊤ := by
  have hd : J.index ∣ q := hi ▸ Subgroup.index_dvd_of_le hX
  rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp hd with h | h
  · exact Or.inr (Subgroup.index_eq_one.mp h)
  · left
    apply le_antisymm _ hX
    apply Subgroup.relIndex_eq_one.mp
    have hh := Subgroup.relIndex_mul_index hX
    rw [hi, h] at hh
    exact Nat.eq_of_mul_eq_mul_right (Fact.out : q.Prime).pos (by simpa only [one_mul] using hh)

private def intervalEnd {G : Type*} [Group G] (X : Subgroup G) (b : Bool) : Subgroup G :=
  if b then ⊤ else X

private theorem le_intervalEnd {G : Type*} [Group G] (X : Subgroup G) (b : Bool) :
    X ≤ intervalEnd X b := by cases b <;> simp [intervalEnd]

private theorem intervalEnd_injective {G : Type*} [Group G] (X : Subgroup G)
    (hX : X ≠ ⊤) : Function.Injective (intervalEnd X) := by
  intro b c h
  cases b <;> cases c <;> simp_all [intervalEnd]

private noncomputable def prime_index_prod_interval_equiv {G T : Type*} [Group G] [Finite G]
    [Group T] {q : ℕ} [Fact q.Prime] (X : Subgroup G) (Z : Subgroup T)
    (hi : X.index = q) (hc : q.Coprime Z.index) :
    {J : Subgroup T // Z ≤ J} × Bool ≃ {J : Subgroup (G × T) // X.prod Z ≤ J} := by
  let f (z : {J : Subgroup T // Z ≤ J} × Bool) : {J : Subgroup (G × T) // X.prod Z ≤ J} :=
    ⟨(intervalEnd X z.2).prod z.1.val,
      fun _ h => ⟨le_intervalEnd X z.2 h.1, z.1.property h.2⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b he
    have hX : X ≠ ⊤ := fun hh => (Fact.out : q.Prime).ne_one (hi.symm.trans (hh ▸ Subgroup.index_top))
    apply Prod.ext
    · apply Subtype.ext
      ext t
      simpa only [f, Subgroup.mem_prod, Subgroup.one_mem, true_and] using
        SetLike.ext_iff.mp (congrArg Subtype.val he) ((1 : G), t)
    · apply intervalEnd_injective X hX
      ext x
      simpa only [f, Subgroup.mem_prod, Subgroup.one_mem, and_true] using
        SetLike.ext_iff.mp (congrArg Subtype.val he) (x, (1 : T))
  · intro J
    obtain ⟨A, B, hA, hB, hJ⟩ := coprime_product_overgroup X Z (by rw [hi]; exact hc) J.property
    rcases prime_index_interval_eq_bottom_or_top X A hi hA with rfl | rfl
    · exact ⟨(⟨B, hB⟩, false), Subtype.ext hJ.symm⟩
    · exact ⟨(⟨B, hB⟩, true), Subtype.ext hJ.symm⟩

private theorem prime_index_prod_interval_equiv_val {G T : Type*} [Group G] [Finite G]
    [Group T] {q : ℕ} [Fact q.Prime] (X : Subgroup G) (Z : Subgroup T)
    (hi : X.index = q) (hc : q.Coprime Z.index) (z : {J : Subgroup T // Z ≤ J} × Bool) :
    (prime_index_prod_interval_equiv X Z hi hc z).val = (intervalEnd X z.2).prod z.1.val := rfl

/-- If the second projected action is trivial modulo the bottom
intersection, the fiber over an unchanged first projection has unit multiplicity. -/
theorem split_coprime_product_fiber_le_of_trivial_second_action
    {U T V : Type*} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime (Nat.card (U × T))) (X : Subgroup U) (Z J : Subgroup T)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (htriv : ∀ g ∈ J, quotientModuleAction ρ L hL (1, g) = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = X.prod J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let Y := X.prod Z
  let P := X.prod J
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = P} := Fintype.ofFinite _
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum_of_indices Y ρ L (fun k _ => hL k)
    (coprime_relative_index_cast_ne_zero hc Y) P]
  apply split_projection_coordinate_sum_le_of_unit_multiplicity
  intro z
  let H := z.val.val.1
  let D := z.val.val.2
  let σ := quotientModuleAction (ρ.comp H.subtype) D
    (fun t => z.val.property.2.2 t.val t.property)
  let A := linear_fixed_submodule (Y.subgroupOf H) σ
  let F := linear_fixed_submodule ⊤ σ
  have he : A = F := by
    apply le_antisymm
    · intro v hv t _
      have ht : t.val ∈ P := z.property ▸ t.property
      have hHP : H = P := z.property
      let u : H := ⟨(t.val.1, 1), hHP.ge (show (t.val.1, 1) ∈ P from ⟨ht.1, J.one_mem⟩)⟩
      let w : H := ⟨(1, t.val.2), hHP.ge (show (1, t.val.2) ∈ P from ⟨X.one_mem, ht.2⟩)⟩
      have hw : σ w v = v := by
        obtain ⟨x, rfl⟩ := D.mkQ_surjective v
        have hq : L.mkQ (ρ w.val x) = L.mkQ x := by
          change quotientModuleAction ρ L hL (1, t.val.2) (L.mkQ x) = _
          rw [htriv t.val.2 ht.2]
          rfl
        have hx : ρ w.val x - x ∈ L := (Submodule.Quotient.mk_eq_zero _).mp (by
          change L.mkQ _ = 0
          rw [map_sub, hq, sub_self])
        exact sub_eq_zero.mp (show D.mkQ (ρ w.val x) - D.mkQ x = 0 by
          rw [← map_sub]
          exact (Submodule.Quotient.mk_eq_zero _).mpr (z.val.property.2.1 hx))
      have ht' : t = u * w := Subtype.ext (Prod.ext (mul_one _).symm (one_mul _).symm)
      change σ t v = v
      rw [ht', map_mul, LinearEquiv.mul_apply, hw]
      exact hv u (show u.val ∈ Y from ⟨ht.1, Z.one_mem⟩)
    · intro v hv t _
      exact hv t (Subgroup.mem_top t)
  change Nat.card (A ⧸ F.comap A.subtype) = 1
  have hh : F.comap A.subtype = ⊤ := by
    rw [← he, Submodule.comap_subtype_self]
  rw [hh]
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y => ?_⟩, ⟨0⟩⟩
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_top : v ∈ ⊤)).trans
    ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_top : w ∈ ⊤)).symm

set_option maxHeartbeats 1500000 in
/-- A prime-index factor with a scalar of order q combines with a second
factor when each strict second overgroup has a cheap unchanged-first
fiber or contains a nonscalar element. -/
theorem split_coprime_prime_power_comparison_of_cheap_second_fibers
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q) (hj : Z.index = r ^ b) (hq : q ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hn : ∀ J : Subgroup T, Z < J →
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
  let F := ZMod p
  let Q := V ⧸ L
  let Y := X.prod Z
  let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
  let B := splitCoordinateSubgroup Y ρ L (fun k _ => hL k)
  let I := {J : Subgroup (U × T) // Y ≤ J}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  let C := Nat.card (Submodule F Q)
  let R := ∑ W : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F W)
  let φ (J : Subgroup (U × T)) :=
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J}
  have hp : 3 ≤ p := by
    have hp₂ := (Fact.out : p.Prime).two_le
    have hq₂ := (Fact.out : q.Prime).two_le
    have hqle := Nat.le_of_dvd (show 0 < p - 1 by omega) hq
    omega
  have hC : φ Y ≤ C := split_bottom_projection_le_submodules hc Y ρ L (fun k _ => hL k)
  have hR : φ ((⊤ : Subgroup U).prod Z) ≤ R :=
    coprime_projection_fiber_le_codimension_weights hc Y ρ L (fun k _ => hL k) _
  let I₂ := {J : Subgroup T // Z ≤ J}
  let : Fintype I₂ := Fintype.ofFinite _
  have hco : q.Coprime Z.index := by rw [hj]; exact hqr.pow_right b
  have hpairs (J : I₂) : φ (X.prod J.val) + φ ((⊤ : Subgroup U).prod J.val) ≤ C + R := by
    rcases eq_or_lt_of_le J.property with h | h
    · rw [← h]
      exact Nat.add_le_add hC hR
    · rcases hn J.val h with hφ | ⟨g, hg, hns⟩
      · exact Nat.add_le_add hφ
          (coprime_projection_fiber_le_codimension_weights hc Y ρ L (fun k _ => hL k) _)
      · have half (A : Subgroup U) : 2 * φ (A.prod J.val) ≤ R := by
          let P := A.prod J.val
          let x : P := ⟨(1, g), ⟨A.one_mem, hg⟩⟩
          exact twice_coprime_projection_fiber_le_of_nonscalar_element hp hc Y ρ L hL hd P x hns
        have h₁ := half X
        have h₂ := half (⊤ : Subgroup U)
        omega
  have hsource : Nat.card {K : Subgroup E // B ≤ K} ≤ (C + R) * Nat.card I₂ := by
    refine (split_interval_card_le_sum_of_projection_weights Y ρ L (fun k _ => hL k)
      (fun J : I => φ J.val) (fun _ => le_rfl)).trans ?_
    rw [← Equiv.sum_comp (prime_index_prod_interval_equiv X Z hi hco) (fun J : I => φ J.val),
      Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : I₂, (C + R) := Finset.sum_le_sum (fun J _ => by
        rw [Fintype.sum_bool]
        simpa only [prime_index_prod_interval_equiv_val, intervalEnd, Bool.false_eq_true,
          if_true, if_false, add_comm] using hpairs J)
      _ = _ := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]
  let A := Multiplicative (ZMod q)
  have hA : Nat.card A = q := by change Nat.card (ZMod q) = q; rw [Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨W, _, hW, hcount⟩ := prime_power (Fact.out : r.Prime) Z hj
  let : Finite W := Nat.finite_of_card_ne_zero (hW.symm ▸ Z.index_ne_zero_of_finite)
  have hq' : q ∣ Nat.card (ZMod p) - 1 := by rw [Nat.card_eq_fintype_card, ZMod.card]; exact hq
  obtain ⟨f, hf⟩ := exists_injective_prime_character_into_field_units hq'
  let χ := f.comp (MonoidHom.fst A W)
  let D := Multiplicative Q ⋊[linearActionMulAut ((extensionFieldUnitAction F F Q).comp χ)] (A × W)
  have hidx : Nat.card (A × W) = Y.index := by
    change Nat.card (A × W) = (X.prod Z).index
    rw [Nat.card_prod, hA, hW, Subgroup.index_prod, hi]
  have hcard : Nat.card (Subgroup (A × W)) = 2 * Nat.card (Subgroup W) := by
    let e := prime_index_prod_interval_equiv (⊥ : Subgroup A) (⊥ : Subgroup W)
      (Subgroup.index_bot.trans hA) (by rw [Subgroup.index_bot, hW]; exact hco)
    let k := Equiv.subtypeUnivEquiv (p := fun J : Subgroup (A × W) => (⊥ : Subgroup A).prod ⊥ ≤ J)
      (by intro J; rw [Subgroup.bot_prod_bot]; exact bot_le)
    let l := Equiv.subtypeUnivEquiv (p := fun J : Subgroup W => ⊥ ≤ J) (fun _ => bot_le)
    rw [← Nat.card_congr (e.trans k), Nat.card_prod, Nat.card_congr l,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.mul_comm]
  have hmark : Nat.card (Subgroup W) ≤ Nat.card {J : Subgroup (A × W) // χ.comp J.subtype ≠ 1} := by
    have hA' : Nontrivial A := by
      apply Finite.one_lt_card_iff_nontrivial.mp
      rw [hA]
      exact (Fact.out : q.Prime).one_lt
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    let k (J : Subgroup W) : Subgroup (A × W) := (⊤ : Subgroup A).prod J
    have hk (J : Subgroup W) : χ.comp (k J).subtype ≠ 1 := by
      intro he
      apply ha
      apply hf
      have hh := DFunLike.congr_fun he (⟨(a, 1), ⟨Subgroup.mem_top a, J.one_mem⟩⟩ : k J)
      change f a = 1 at hh
      exact hh.trans f.map_one.symm
    let j (J : Subgroup W) : {J : Subgroup (A × W) // χ.comp J.subtype ≠ 1} := ⟨k J, hk J⟩
    have hinj : Function.Injective j := by
      intro J K he
      ext w
      simpa only [j, k, Subgroup.mem_prod, Subgroup.one_mem, true_and] using
        SetLike.ext_iff.mp (congrArg Subtype.val he) ((1 : A), w)
    exact Nat.card_le_card_of_injective j hinj
  have hm := coprime_scalar_model_lower_bound (V := Q)
    (hc.coprime_dvd_right (hidx.symm ▸ Y.index_dvd_card)) χ
  have hsize : C ≤ R := by
    change Nat.card (Submodule F Q) ≤ _
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _ : Submodule F Q, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  refine ⟨D, inferInstance, ?_, ?_⟩
  · have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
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
    change Nat.card Q * Nat.card (A × W) = _
    rw [hQ, hidx]
  · change C * Nat.card (Subgroup (A × W)) + (R - C) * _ ≤ Nat.card (Subgroup D) at hm
    rw [hcard] at hm
    have hprod : (C + R) * Nat.card (Subgroup W) =
        C * (2 * Nat.card (Subgroup W)) + (R - C) * Nat.card (Subgroup W) := by
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      congr 1
      omega
    exact hsource.trans ((Nat.mul_le_mul_left _ hcount).trans
      (hprod.le.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hmark) _).trans hm)))

set_option maxHeartbeats 1500000 in
/-- A prime-index factor with a scalar of order q combines with a second
factor when each strict overgroup of its bottom acts trivially or contains
a nonscalar element. -/
theorem split_coprime_prime_power_comparison_of_trivial_or_nonscalar_second_action
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q) (hj : Z.index = r ^ b) (hq : q ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hn : ∀ J : Subgroup T, Z < J →
      (∀ g ∈ J, quotientModuleAction ρ L hL (1, g) = 1) ∨
      ∃ g ∈ J, ∀ c : ZMod p, Module.End.eigenspace
        (quotientModuleAction ρ L hL (1, g)).toLinearMap c ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  apply split_coprime_prime_power_comparison_of_cheap_second_fibers hc hqr X Z hi hj hq ρ L hL hd
  intro J hJ
  exact (hn J hJ).imp_left
    (split_coprime_product_fiber_le_of_trivial_second_action hc X Z J ρ L hL)

set_option maxHeartbeats 1500000 in
/-- Two fibers containing a nonscalar element in the second factor can
share one scalar weight. The comparison only needs a scalar of order q. -/
theorem split_coprime_two_prime_comparison_of_nonscalar_second_factor
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q) (hj : Z.index = r) (hq : q ∣ p - 1)
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (g : T) (hg : ∀ c : ZMod p, Module.End.eigenspace
      (quotientModuleAction ρ L hL (1, g)).toLinearMap c ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  apply split_coprime_prime_power_comparison_of_trivial_or_nonscalar_second_action hc hqr X Z hi
    (hj.trans (pow_one r).symm) hq ρ L hL hd
  intro J hJ
  rcases prime_index_interval_eq_bottom_or_top Z J hj hJ.le with h | rfl
  · exact (hJ.ne h.symm).elim
  · exact Or.inr ⟨g, Subgroup.mem_top g, hg⟩

/-- If the group order is coprime to the field-unit order, a scalar
element of a nonzero module acts trivially. -/
theorem scalar_action_eq_one_of_coprime_unit_order
    {T V : Type*} [Group T] [AddCommGroup V] [Nontrivial V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : (Nat.card T).Coprime (p - 1)) (ρ : T →* V ≃ₗ[ZMod p] V) (g : T)
    (c : ZMod p) (h : Module.End.eigenspace (ρ g).toLinearMap c = ⊤) :
    ρ g = 1 := by
  let F := ZMod p
  let η := extensionFieldUnitAction F F V
  have he (v : V) : ρ g v = c • v :=
    Module.End.mem_eigenspace_iff.mp (h.symm ▸ (Submodule.mem_top : v ∈ ⊤))
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hc₀ : c ≠ 0 := by
    intro hz
    apply hv
    apply (ρ g).injective
    simp [he, hz]
  let u := Units.mk0 c hc₀
  have hu : ρ g = η u := by
    apply LinearEquiv.ext
    intro x
    exact he x
  have hη : Function.Injective η := by
    intro a b hab
    apply Units.ext
    apply smul_left_injective F hv
    exact DFunLike.congr_fun hab v
  have hd : orderOf u ∣ Nat.card T := by
    apply Dvd.dvd.trans _ (orderOf_dvd_natCard g)
    apply orderOf_dvd_of_pow_eq_one
    apply hη
    rw [map_pow, ← hu, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
  have hunit : orderOf u ∣ p - 1 := by
    have hh := orderOf_dvd_natCard u
    rwa [Nat.card_eq_fintype_card, ZMod.card_units] at hh
  have hu₁ : u = 1 := orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hd hunit))
  rw [hu, hu₁, map_one]

/-- A second factor of order coprime to the field-unit order
automatically satisfies the trivial-or-nonscalar condition. -/
theorem split_coprime_prime_power_comparison_of_second_order_coprime_to_units
    {U T V : Type} [Group U] [Finite U] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p q r b : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    [Module (ZMod p) V] (hc : p.Coprime (Nat.card (U × T))) (hqr : q.Coprime r)
    (X : Subgroup U) (Z : Subgroup T) (hi : X.index = q) (hj : Z.index = r ^ b)
    (hq : q ∣ p - 1) (ht : (Nat.card T).Coprime (p - 1))
    (ρ : U × T →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hd : 5 ≤ Module.finrank (ZMod p) (V ⧸ L)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] (U × T)
    let B := splitCoordinateSubgroup (X.prod Z) ρ L (fun k _ => hL k)
    ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let Q := V ⧸ L
  have hpos : 0 < Module.finrank (ZMod p) (V ⧸ L) := by omega
  let : Nontrivial Q := Module.nontrivial_of_finrank_pos hpos
  let σ := (quotientModuleAction ρ L hL).comp (MonoidHom.inr U T)
  apply split_coprime_prime_power_comparison_of_trivial_or_nonscalar_second_action
    hc hqr X Z hi hj hq ρ L hL hd
  intro J _
  by_cases h : ∀ g ∈ J, σ g = 1
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨g, hg, hne⟩ := h
    exact ⟨g, hg, fun c he => hne (scalar_action_eq_one_of_coprime_unit_order ht σ g c he)⟩

end LeftToSolve.MO242299
