import SmallCoprimeDegree

namespace LeftToSolve.MO242299

universe u

/-- A graph in the quotient by the prescribed vertical subspace,
with the domain embedded in the horizontal summand. -/
def submoduleProjectionGraph {F A W : Type*}
    [Field F] [AddCommGroup A] [Module F A] [AddCommGroup W] [Module F W]
    (D : Submodule F A) (Q : Submodule F W) (f : D →ₗ[F] W ⧸ Q) :
    Submodule F (A × W) :=
  (f.graph.map (D.subtype.prodMap LinearMap.id)).comap (LinearMap.id.prodMap Q.mkQ)

theorem mem_submoduleProjectionGraph_iff {F A W : Type*}
    [Field F] [AddCommGroup A] [Module F A] [AddCommGroup W] [Module F W]
    (D : Submodule F A) (Q : Submodule F W) (f : D →ₗ[F] W ⧸ Q) (a : A) (w : W) :
    (a, w) ∈ submoduleProjectionGraph D Q f ↔ ∃ x : D, x.val = a ∧ f x = Q.mkQ w := by
  change (a, Q.mkQ w) ∈ f.graph.map (D.subtype.prodMap LinearMap.id) ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, he⟩
    have hxy' : y = f x := (f.mem_graph_iff _).mp hxy
    exact ⟨x, congrArg Prod.fst he, hxy'.symm.trans (congrArg Prod.snd he)⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨(x, f x), rfl, Prod.ext rfl hx⟩

theorem submoduleProjectionGraph_map_fst {F A W : Type*}
    [Field F] [AddCommGroup A] [Module F A] [AddCommGroup W] [Module F W]
    (D : Submodule F A) (Q : Submodule F W) (f : D →ₗ[F] W ⧸ Q) :
    (submoduleProjectionGraph D Q f).map (LinearMap.fst F A W) = D := by
  ext a
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨x, w⟩, hx, rfl⟩
    obtain ⟨v, rfl, _⟩ := (mem_submoduleProjectionGraph_iff D Q f x w).mp hx
    exact v.property
  · intro ha
    obtain ⟨w, hw⟩ := Q.mkQ_surjective (f ⟨a, ha⟩)
    exact ⟨(a, w), (mem_submoduleProjectionGraph_iff D Q f a w).mpr ⟨⟨a, ha⟩, rfl, hw.symm⟩, rfl⟩

theorem submoduleProjectionGraph_comap_inr {F A W : Type*}
    [Field F] [AddCommGroup A] [Module F A] [AddCommGroup W] [Module F W]
    (D : Submodule F A) (Q : Submodule F W) (f : D →ₗ[F] W ⧸ Q) :
    (submoduleProjectionGraph D Q f).comap (LinearMap.inr F A W) = Q := by
  ext w
  change (0, w) ∈ submoduleProjectionGraph D Q f ↔ w ∈ Q
  rw [mem_submoduleProjectionGraph_iff]
  constructor
  · rintro ⟨x, hx, he⟩
    have hz : x = 0 := Subtype.ext hx
    rw [hz, map_zero] at he
    exact (Submodule.Quotient.mk_eq_zero _).mp he.symm
  · intro hw
    exact ⟨0, rfl, (map_zero f).trans ((Submodule.Quotient.mk_eq_zero _).mpr hw).symm⟩

theorem submoduleProjectionGraph_injective {F A W : Type*}
    [Field F] [AddCommGroup A] [Module F A] [AddCommGroup W] [Module F W] :
    Function.Injective
      (fun z : Σ D : Submodule F A, Σ Q : Submodule F W, D →ₗ[F] W ⧸ Q =>
        submoduleProjectionGraph z.1 z.2.1 z.2.2) := by
  rintro ⟨D, Q, f⟩ ⟨E, R, g⟩ he
  have hDE := congrArg (fun U : Submodule F (A × W) => U.map (LinearMap.fst F A W)) he
  rw [submoduleProjectionGraph_map_fst, submoduleProjectionGraph_map_fst] at hDE
  change D = E at hDE
  subst E
  have hQR := congrArg (fun U : Submodule F (A × W) => U.comap (LinearMap.inr F A W)) he
  rw [submoduleProjectionGraph_comap_inr, submoduleProjectionGraph_comap_inr] at hQR
  change Q = R at hQR
  subst R
  change submoduleProjectionGraph D Q f = submoduleProjectionGraph D Q g at he
  have hfg : f = g := by
    ext x
    obtain ⟨w, hw⟩ := Q.mkQ_surjective (f x)
    have hmem : (x.val, w) ∈ submoduleProjectionGraph D Q f :=
      (mem_submoduleProjectionGraph_iff D Q f _ _).mpr ⟨x, rfl, hw.symm⟩
    rw [he] at hmem
    obtain ⟨y, hy, hh⟩ := (mem_submoduleProjectionGraph_iff D Q g _ _).mp hmem
    have hxy : y = x := Subtype.ext hy
    rw [hxy, hw] at hh
    exact hh.symm
  subst g
  rfl

open Classical in
/-- The subspaces of a product admit independent graph contributions
for each horizontal image and vertical intersection. -/
theorem sum_projection_graph_weights_le_card_submodule_prod {A W : Type*}
    [AddCommGroup A] [Finite A] [AddCommGroup W] [Finite W]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) W]
    [Fintype (Submodule (ZMod p) A)] [Fintype (Submodule (ZMod p) W)] :
    (∑ D : Submodule (ZMod p) A, ∑ Q : Submodule (ZMod p) W,
      p ^ (Module.finrank (ZMod p) D * Module.finrank (ZMod p) (W ⧸ Q))) ≤
      Nat.card (Submodule (ZMod p) (A × W)) := by
  let F := ZMod p
  let (Q : Submodule F W) : Finite (W ⧸ Q) := Finite.of_surjective Q.mkQ Q.mkQ_surjective
  let (D : Submodule F A) (Q : Submodule F W) : Finite (D →ₗ[F] W ⧸ Q) :=
    Finite.of_injective (fun f => (f : D → W ⧸ Q)) DFunLike.coe_injective
  have hc (D : Submodule F A) (Q : Submodule F W) :
      Nat.card (D →ₗ[F] W ⧸ Q) =
        p ^ (Module.finrank F D * Module.finrank F (W ⧸ Q)) := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod, Module.finrank_linearMap]
  have h := Nat.card_le_card_of_injective _ (submoduleProjectionGraph_injective (F := F) (A := A) (W := W))
  rw [Nat.card_sigma] at h
  simp only [Nat.card_sigma, hc] at h
  exact h

open Classical in
set_option maxHeartbeats 850000 in
/-- Fixed padding of arbitrary dimension absorbs the two-block
weight at order two once the full space has dimension at least five. -/
theorem order_two_two_block_weight_with_arbitrary_padding_le_card_submodules {A V : Type*}
    [AddCommGroup A] [Finite A] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) V]
    (hd : 5 ≤ Module.finrank (ZMod p) V)
    (hA : Module.finrank (ZMod p) A + 4 ≤ Module.finrank (ZMod p) V) :
    Nat.card (Submodule (ZMod p) A) * (p ^ 4 + 1 + (p ^ 2 + 1) * p ^ 2) ≤
      Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let C := p ^ 4 + 1 + (p ^ 2 + 1) * p ^ 2
  by_cases ha : Module.finrank F A ≤ 1
  · have h5 : Module.finrank F (Fin 5 → F) = 5 := by simp
    obtain ⟨i, hi⟩ := (finrank_le_iff_exists_linearMap (R := F) (M := Fin 5 → F) (M' := V)).mp
      (h5.trans_le hd)
    exact (card_submodule_mul_two_block_weight_le_of_five (V := Fin 5 → F) h5 ha).trans
      (Nat.card_le_card_of_injective (Submodule.map i) (Submodule.map_injective_of_injective hi))
  let W := Fin 4 → F
  have hw : Module.finrank F W = 4 := by simp [W]
  obtain ⟨i, hi⟩ := (finrank_le_iff_exists_linearMap (R := F) (M := A × W) (M' := V)).mp (by
    rw [Module.finrank_prod, hw]
    exact hA)
  refine le_trans ?_ (Nat.card_le_card_of_injective (Submodule.map i) (Submodule.map_injective_of_injective hi))
  let : Fintype (Submodule F A) := Fintype.ofFinite _
  let : Fintype (Submodule F W) := Fintype.ofFinite _
  let L : Finset (Submodule F W) := Finset.univ.filter (fun Q => Module.finrank F Q = 1)
  have hl : p ^ 3 ≤ L.card := by
    have hg := prime_pow_mul_le_card_submodules_finrank (V := W) (p := p) (k := 1)
      (show 1 ≤ Module.finrank F W by rw [hw]; decide)
    rw [hw] at hg
    change p ^ 3 ≤ _ at hg
    simpa [L, Fintype.card_subtype, Nat.card_eq_fintype_card] using hg
  have hz : (⊥ : Submodule F W) ∉ L := by simp [L]
  let w (D : Submodule F A) (Q : Submodule F W) := p ^ (Module.finrank F D * Module.finrank F (W ⧸ Q))
  have hq (Q : Submodule F W) : Module.finrank F (W ⧸ Q) = 4 - Module.finrank F Q := by
    have h := Q.finrank_quotient_add_finrank
    rw [hw] at h
    omega
  have hsingle (D : Submodule F A) : p ^ (Module.finrank F D * 4) ≤ ∑ Q, w D Q := by
    have h := Finset.single_le_sum (f := w D) (fun Q _ => Nat.zero_le _) (Finset.mem_univ (⊥ : Submodule F W))
    simpa [w, hq] using h
  have hp := (Fact.out : p.Prime).two_le
  have hp2 : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  have hc : C ≤ 3 * p ^ 4 := by
    dsimp [C]
    rw [add_mul, one_mul, ← pow_add]
    change p ^ 4 + 1 + (p ^ 4 + p ^ 2) ≤ _
    have h4 : 4 * p ^ 2 ≤ p ^ 4 := by
      rw [show 4 = 2 + 2 by decide, pow_add]
      exact Nat.mul_le_mul_right _ hp2
    omega
  have hnonzero (D : Submodule F A) (hD : D ≠ ⊥) : C ≤ ∑ Q, w D Q := by
    have hpos : 1 ≤ Module.finrank F D := by
      by_contra! h
      exact hD (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega)))
    have hh : (∑ Q ∈ insert ⊥ L, w D Q) ≤ ∑ Q, w D Q :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_insert hz] at hh
    have he (Q : Submodule F W) (hQ : Q ∈ L) : w D Q = p ^ (Module.finrank F D * 3) := by
      have h : Module.finrank F Q = 1 := (Finset.mem_filter.mp hQ).2
      simp [w, hq, h]
    rw [Finset.sum_const_nat he] at hh
    have h0 : w D ⊥ = p ^ (Module.finrank F D * 4) := by simp [w, hq]
    rw [h0] at hh
    have hp0 := (Fact.out : p.Prime).pos
    calc
      _ ≤ 3 * p ^ 4 := hc
      _ ≤ p ^ 4 + p ^ 6 := by
        rw [show 6 = 2 + 4 by decide, pow_add]
        have h := Nat.mul_le_mul_right (p ^ 4) (show 2 ≤ p ^ 2 by omega)
        omega
      _ ≤ _ := hh.trans' (by
        rw [show 6 = 3 + 3 by decide, pow_add]
        exact Nat.add_le_add (Nat.pow_le_pow_right hp0 (by omega))
          (Nat.mul_le_mul hl (Nat.pow_le_pow_right hp0 (by omega))))
  have htop : 2 * C ≤ ∑ Q, w ⊤ Q := by
    refine le_trans ?_ (hsingle ⊤)
    rw [finrank_top]
    have hdim : 8 ≤ Module.finrank F A * 4 := by omega
    refine le_trans ?_ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hdim)
    have hp4 : 16 ≤ p ^ 4 := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 4
    calc
      _ ≤ 2 * (3 * p ^ 4) := Nat.mul_le_mul_left _ hc
      _ = 6 * p ^ 4 := by ring
      _ ≤ p ^ 4 * p ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ = p ^ 8 := by rw [← pow_add]
  have htb : (⊤ : Submodule F A) ≠ ⊥ := by
    intro he
    have h := congrArg (fun D : Submodule F A => Module.finrank F D) he
    rw [finrank_top, finrank_bot] at h
    omega
  let lower (D : Submodule F A) := if D = ⊥ then 0 else if D = ⊤ then 2 * C else C
  have hlower : (∑ D : Submodule F A, C) = ∑ D : Submodule F A, lower D := by
    apply Nat.add_right_cancel (m := C)
    calc
      _ = ∑ D : Submodule F A, (C + (if D = ⊤ then C else 0)) := by
        conv_rhs => rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      _ = ∑ D : Submodule F A, (lower D + (if D = ⊥ then C else 0)) := by
        apply Finset.sum_congr rfl
        intro D _
        by_cases h0 : D = ⊥
        · simp [lower, h0, htb.symm]
        · by_cases h1 : D = ⊤ <;> simp [lower, h0, h1, htb, two_mul]
      _ = _ := by
        conv_lhs => rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hsum : (∑ D : Submodule F A, lower D) ≤ ∑ D : Submodule F A, ∑ Q, w D Q := by
    apply Finset.sum_le_sum
    intro D _
    by_cases h0 : D = ⊥
    · simp [lower, h0]
    by_cases h1 : D = ⊤
    · subst D
      simpa [lower, htb] using htop
    · simpa [lower, h0, h1] using hnonzero D h0
  calc
    _ = ∑ D : Submodule F A, C := by
      change Nat.card (Submodule F A) * C = _
      simp [← Nat.card_eq_fintype_card]
    _ = _ := hlower
    _ ≤ _ := hsum
    _ ≤ _ := sum_projection_graph_weights_le_card_submodule_prod

/-- Two moving order-two blocks fit the central weight with arbitrary fixed
padding. -/
theorem split_projection_coordinate_sum_le_of_two_moving_order_two_blocks_with_arbitrary_padding {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (hd₅ : 5 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hm : orderOf (p : ZMod q) = 2)
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        2 * orderOf (p : ZMod q)) :
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤ Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let A := linear_fixed_submodule (⊤ : Subgroup J) τ
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have he : Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) :=
    Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
  have hW : Module.finrank F W = 4 := hw.trans (by rw [hm])
  rw [hW] at he
  have hquot : Module.finrank F (V ⧸ M) ≤ Module.finrank F (V ⧸ L) := by
    have hh := (M.map L.mkQ).finrank_quotient_add_finrank
    rw [(Submodule.quotientQuotientEquivQuotient L M (le_invariantSpan (ρ.comp J.subtype) L)).finrank_eq] at hh
    change Module.finrank F (V ⧸ M) + Module.finrank F (M.map L.mkQ) =
      Module.finrank F (V ⧸ L) at hh
    omega
  have hA := he.trans_le hquot
  have hs := split_projection_coordinate_sum_le_of_two_moving_blocks hG hc Y ρ L J (by omega) hw
  change _ ≤ Nat.card (Submodule F A) * (p ^ (2 * orderOf (p : ZMod q)) + 1 +
    (p ^ orderOf (p : ZMod q) + 1) * p ^ orderOf (p : ZMod q)) at hs
  rw [hm] at hs
  exact hs.trans (order_two_two_block_weight_with_arbitrary_padding_le_card_submodules hd₅ hA)

/-- With block dimension at least two, every projection fits in the
central subspace count from the third active dimension onward. -/
theorem split_projection_fiber_card_le_of_large_blocks_and_dimension {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd₃ : 3 * orderOf (p : ZMod q) ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hm : 2 ≤ orderOf (p : ZMod q)) (J : Subgroup G) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let m := orderOf (p : ZMod q)
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  obtain ⟨k, hk⟩ := order_dvd_finrank_averaging_kernel (hG.to_subgroup J) τ hr
  change Module.finrank F W = m * k at hk
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k := by omega
  rcases hcases with h | h | h | h | h | h
  · have hW : W = ⊥ := Submodule.finrank_eq_zero.mp (by rw [hk, h, mul_zero])
    have hτ : τ = 1 := by
      have hker := LinearMap.ker_eq_bot.mp hW
      have hfix (v : V ⧸ M) : subgroup_average (⊤ : Subgroup J) τ v = v :=
        hker (subgroup_average_eq_self_of_fixed _ τ hr _ (subgroup_average_fixed _ τ v))
      ext g v
      change τ g v = v
      have hh := subgroup_average_fixed (⊤ : Subgroup J) τ v ⟨g, Subgroup.mem_top g⟩
      change τ g (subgroup_average (⊤ : Subgroup J) τ v) =
        subgroup_average (⊤ : Subgroup J) τ v at hh
      rwa [hfix] at hh
    exact split_inactive_projection_coordinate_sum_le Y ρ L J hτ
  · have hW : Module.finrank F W = m := by rw [hk, h, mul_one]
    by_cases hm₄ : 4 ≤ orderOf (p : ZMod q)
    swap
    · exact split_one_block_projection_coordinate_sum_le_of_small_order_and_large_quotient
        hG hc Y ρ L J (by omega) hm (by omega) hW
    refine split_one_block_projection_coordinate_sum_le_of_capacity hG hc Y ρ L J (by omega) hW (Or.inl ?_)
    have he : Module.finrank F (Fin m → F) = m := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hh := prime_pow_finrank_add_one_le_card_submodules (V := Fin m → F)
      (show 4 ≤ Module.finrank F (Fin m → F) by rwa [he])
    rwa [he] at hh
  · have hW : Module.finrank F W = 2 * m := by rw [hk, h, Nat.mul_comm]
    by_cases h₂ : orderOf (p : ZMod q) = 2
    · exact split_projection_coordinate_sum_le_of_two_moving_order_two_blocks_with_arbitrary_padding
        hG hc Y ρ L J (by rw [h₂] at hd₃; omega) h₂ hW
    · exact split_projection_coordinate_sum_le_submodules_of_two_moving_blocks hG hc Y ρ L J (by omega) hW
  · have hW : Module.finrank F W = 3 * m := by rw [hk, h, Nat.mul_comm]
    exact split_projection_coordinate_sum_le_submodules_of_three_moving_blocks hG hc Y ρ L J (by omega) hW
  · have hW : Module.finrank F W = 4 * m := by rw [hk, h, Nat.mul_comm]
    exact split_projection_coordinate_sum_le_submodules_of_four_moving_blocks hG hc Y ρ L J (by omega) hW
  · have hW : Module.finrank F W = k * m := hk.trans (mul_comm _ _)
    exact split_projection_coordinate_sum_le_submodules_of_many_moving_blocks hG hc Y ρ L J h hm hW

/-- The coprime exact-index total comparison for every relative dimension
when the moving block dimension is at least two. -/
theorem coprime_prime_power_total_comparison_of_large_blocks {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hm : 2 ≤ orderOf (p : ZMod q)) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let P : Sylow q G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  by_cases hlt : Module.finrank (ZMod p) (V ⧸ L) < 3 * orderOf (p : ZMod q)
  · exact coprime_prime_power_total_comparison_below_fourth_active_dimension_of_large_blocks S B hi hc (show Module.finrank (ZMod p) (V ⧸ L) < 4 * orderOf (p : ZMod q) by omega) hm
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨hcard, hcount⟩ := split_prime_power_total_comparison_of_projection_bounds
    Y ρ L hL hy
    (split_projection_fiber_card_le_of_large_blocks_and_dimension P.isPGroup' hc Y ρ L hL hy (Nat.le_of_not_gt hlt) hm)
  exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance,
    hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

end LeftToSolve.MO242299
