import ElementaryProjectionComparison

namespace LeftToSolve.MO242299

open Classical in
/-- In a prime relative layer of an abelian normal subgroup, factoring
the bottom intersection inside its normalizer gives a cyclic extension.
When the full quotient index is a power of the other prime, the resulting
normalizer interval compares with a coprime-by-elementary model. -/
theorem abelian_prime_layer_normalizer_model {G : Type} [Group G] [Finite G]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (H N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hrel : H.relIndex N = q) {a : ℕ}
    (hi : H.index = p ^ a * q) (hQ : (H.map (QuotientGroup.mk' N)).index = p ^ a) :
    let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
    let L := H.subgroupOf T
    ∀ [Fintype {K : Subgroup T // L ≤ K}],
      ∃ (c : ℕ) (V : Type) (_ : AddCommGroup V) (_ : Finite V) (_ : Module (ZMod p) V)
        (ψ : Multiplicative V →* MulAut (Multiplicative (ZMod q))),
        let Δ := Multiplicative (ZMod q) ⋊[ψ] Multiplicative V
        ∃ _ : Fintype (Subgroup Δ), c ≤ a ∧ Nat.card V = p ^ c ∧
          ∀ w : ℕ → ℕ, (∑ K : {K : Subgroup T // L ≤ K}, w (L.relIndex K.val)) ≤
            ∑ K : Subgroup Δ, w (Nat.card K) := by
  classical
  let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
  let L := H.subgroupOf T
  dsimp only
  intro iL
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hHT : H ≤ T := by
    apply Subgroup.le_normalizer_iff.mpr
    intro x hx y hy
    exact ⟨H.mul_mem (H.mul_mem hx hy.1) (H.inv_mem hx), (inferInstance : N.Normal).conj_mem y hy.2 x⟩
  have hNT : N ≤ T := by
    apply Subgroup.le_normalizer_iff.mpr
    intro x hx y hy
    have hc : x * y = y * x := congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : N) ⟨y, hy.2⟩)
    rw [hc, mul_assoc, mul_inv_cancel, mul_one]
    exact hy
  have hSup : (H ⊔ N).index = p ^ a := by
    have hm : (H.map (QuotientGroup.mk' N)).index = (H ⊔ N).index := by
      rw [Subgroup.index_map, QuotientGroup.ker_mk',
        MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N), Subgroup.index_top, mul_one]
    exact hm.symm.trans hQ
  have hdiv := Subgroup.index_dvd_of_le (sup_le hHT hNT)
  rw [hSup] at hdiv
  obtain ⟨b, hb, hT⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  let c := a - b
  have hL : L.index = p ^ c * q := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos b)
    have h := Subgroup.relIndex_mul_index hHT
    change L.index * T.index = H.index at h
    rw [hT, hi] at h
    have he : a = c + b := (Nat.sub_add_cancel hb).symm
    calc
      _ = p ^ a * q := h
      _ = _ := by
        conv_lhs => rw [he, pow_add]
        simp only [mul_comm, mul_left_comm]
  let NT := N.subgroupOf T
  let M := (H ⊓ N).subgroupOf T
  let : M.Normal := Subgroup.normal_in_normalizer
  let τ := QuotientGroup.mk' M
  let K := NT.map τ
  let B := L.map τ
  have hML : M ≤ L := Subgroup.subgroupOf_mono _ inf_le_left
  have hMN : M ≤ NT := Subgroup.subgroupOf_mono _ inf_le_right
  have hτ : τ.ker = M := QuotientGroup.ker_mk' _
  have hs : Nat.card K = q := by
    rw [← Subgroup.relIndex_ker, hτ]
    change (L ⊓ NT).relIndex NT = q
    rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_subgroupOf hNT]
    exact hrel
  let : NT.Normal := (inferInstance : N.Normal).comap T.subtype
  let : K.Normal := (inferInstance : NT.Normal).map τ (QuotientGroup.mk'_surjective M)
  let S := primeCyclicQuotientExtension K hq hs
  have hBK : Disjoint B K := by
    apply Subgroup.disjoint_def.mpr
    rintro y ⟨x, hx, rfl⟩ hK
    have h : x ∈ K.comap τ := hK
    change x ∈ (NT.map τ).comap τ at h
    rw [Subgroup.comap_map_eq_self (hτ.symm ▸ hMN)] at h
    have hxM : x ∈ M := ⟨hx, h⟩
    exact MonoidHom.mem_ker.mp (hτ.symm ▸ hxM)
  have hd : Disjoint B S.rightHom.ker := (QuotientGroup.ker_mk' K).symm ▸ hBK
  have hIdx : B.index = L.index :=
    L.index_map_eq (QuotientGroup.mk'_surjective M) (hτ.symm ▸ hML)
  have hiS := extension_disjoint_bottom_index S B hd
  change B.index = (B.map S.rightHom).index * Nat.card (ZMod q) at hiS
  rw [hIdx, hL, Nat.card_eq_fintype_card, ZMod.card] at hiS
  have hiSq := Nat.eq_of_mul_eq_mul_right hq.pos hiS.symm
  let : Fintype {J : Subgroup (T ⧸ M) // B ≤ J} := Fintype.ofFinite _
  obtain ⟨V, _, _, _, ψ, iΔ, hsize, hall⟩ :=
    lift_coprime_prime_layer_over_elementary hpq S B hd hiSq
  let Δ := Multiplicative (ZMod q) ⋊[ψ] Multiplicative V
  have hsizeV : Nat.card V = p ^ c := by
    change Nat.card Δ = B.index at hsize
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hIdx, hL] at hsize
    change Nat.card (ZMod q) * Nat.card V = p ^ c * q at hsize
    rw [Nat.card_eq_fintype_card (α := ZMod q), ZMod.card, mul_comm (p ^ c) q] at hsize
    exact Nat.eq_of_mul_eq_mul_left hq.pos hsize
  exact ⟨c, V, inferInstance, inferInstance, inferInstance, ψ, iΔ, Nat.sub_le a b, hsizeV,
    fun w => (weighted_relIndex_sum_map_of_ker_le L τ (QuotientGroup.mk'_surjective M)
      (hτ.symm ▸ hML) w).trans_le (hall w)⟩

private theorem weighted_sum_le_of_rank_embedding {A D : Type*} [Fintype A] [Fintype D]
    (e : A ↪ D) (s : A → ℕ) (t : D → ℕ) (h : ∀ x, s x ≤ t (e x)) :
    (∑ x, s x) ≤ ∑ y, t y := by
  calc
    _ ≤ ∑ x, t (e x) := Finset.sum_le_sum (fun x _ => h x)
    _ = ∑ y ∈ Finset.univ.map e, t y := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

open Classical in
set_option maxHeartbeats 600000 in
/-- An abelian normal layer of relative index `q` over a prime-power
quotient admits one coprime-by-elementary comparison for all rank weights. -/
theorem lift_abelian_prime_layer_over_prime_power {G : Type} [Group G] [Finite G]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (H N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hrel : H.relIndex N = q) {a : ℕ}
    (hi : H.index = p ^ a * q)
    [Fintype {K : Subgroup G // H ≤ K}] :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Finite V) (_ : Module (ZMod p) V)
      (ψ : Multiplicative V →* MulAut (Multiplicative (ZMod q))),
      let Δ := Multiplicative (ZMod q) ⋊[ψ] Multiplicative V
      ∃ _ : Fintype (Subgroup Δ), Nat.card Δ = H.index ∧
        ∀ w : ℕ → ℕ, (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
          ∑ K : Subgroup Δ, w (Nat.card K) := by
  classical
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
  let L := H.subgroupOf T
  let Q := H.map (QuotientGroup.mk' N)
  let : Fintype {J : Subgroup (G ⧸ N) // Q ≤ J} := Fintype.ofFinite _
  let : Fintype {J : Subgroup T // L ≤ J} := Fintype.ofFinite _
  have hQ : Q.index = p ^ a := by
    have h := quotient_relIndex_mul N (show H ≤ ⊤ from le_top)
    rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
      Subgroup.relIndex_top_right, Subgroup.relIndex_top_right,
      Subgroup.relIndex_top_left, mul_one, hrel, hi] at h
    exact Nat.eq_of_mul_eq_mul_right hq.pos h
  have hc : ¬ q ∣ Q.index := by
    rw [hQ]
    exact hq.coprime_iff_not_dvd.mp (((Nat.coprime_primes hp hq).mpr hpq).symm.pow_right a)
  obtain ⟨c, V, _, _, _, ψ, iSmall, hca, hV, hlocal⟩ :=
    abelian_prime_layer_normalizer_model hpq H N hrel hi hQ
  let W := Fin (a - c) → ZMod p
  let X := V × W
  let D := Multiplicative X
  let ψ' : D →* MulAut (Multiplicative (ZMod q)) :=
    ψ.comp (MonoidHom.fst (Multiplicative V) (Multiplicative W))
  let Δ := Multiplicative (ZMod q) ⋊[ψ'] D
  let Small := Multiplicative (ZMod q) ⋊[ψ] Multiplicative V
  let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let iΔ : Fintype (Subgroup Δ) := Fintype.ofFinite _
  let R := SemidirectProduct.toGroupExtension ψ'
  let π := R.rightHom
  have hD : Nat.card D = p ^ a := by
    change Nat.card (V × W) = p ^ a
    have hW : Nat.card W = p ^ (a - c) := by
      simp [W, Nat.card_eq_fintype_card, ZMod.card]
    rw [Nat.card_prod, hV, hW, ← pow_add, Nat.add_sub_of_le hca]
  have hsize : Nat.card Δ = H.index := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hD, hi, mul_comm]
    exact congrArg (p ^ a * ·) ((Nat.card_eq_fintype_card (α := ZMod q)).trans (ZMod.card q))
  let eV : Multiplicative V →* D := MonoidHom.inl (Multiplicative V) (Multiplicative W)
  let eSmall : Small →* Δ := SemidirectProduct.map (MonoidHom.id _) eV (fun _ => rfl)
  have hSmall : Function.Injective eSmall := by
    intro x y he
    exact SemidirectProduct.ext (congrArg (fun z : Δ => z.left) he)
      (congrArg (fun z : Δ => z.right.1) he)
  let pad : Subgroup Small ↪ Subgroup Δ :=
    ⟨Subgroup.map eSmall, Subgroup.map_injective hSmall⟩
  have hpad (J : Subgroup Small) : Nat.card (pad J) = Nat.card J :=
    Subgroup.card_map_of_injective hSmall
  obtain ⟨e, he⟩ := prime_power_interval_rank_embedding Q hQ
  let : Fintype X := Fintype.ofFinite _
  have hfin : Module.finrank (ZMod p) X = a := by
    have hf := Module.card_eq_pow_finrank (K := ZMod p) (V := X)
    rw [← Nat.card_eq_fintype_card, ZMod.card] at hf
    exact Nat.pow_right_injective hp.one_lt (hf.symm.trans hD)
  let el : (Fin a → ZMod p) ≃ₗ[ZMod p] X :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using hfin.symm)
  let ed : Multiplicative (Fin a → ZMod p) ≃* D := el.toAddEquiv.toMultiplicative
  let up : {J : Subgroup (G ⧸ N) // Q ≤ J} ↪ Subgroup Δ :=
    (e.trans ed.mapSubgroup.toEquiv.toEmbedding).trans
      ⟨Subgroup.comap π, Subgroup.comap_injective R.rightHom_surjective⟩
  have hker : Nat.card π.ker = q := by
    change Nat.card R.rightHom.ker = q
    rw [← R.range_inl_eq_ker_rightHom,
      ← Nat.card_congr (MonoidHom.ofInjective R.inl_injective).toEquiv]
    exact (Nat.card_eq_fintype_card (α := ZMod q)).trans (ZMod.card q)
  have hup (J : {J : Subgroup (G ⧸ N) // Q ≤ J}) :
      Nat.card (up J) = q * Q.relIndex J.val := by
    let Y := ed.mapSubgroup (e J)
    have h := relIndex_eq_kernel_rank_mul_image_card π ⊥ (Y.comap π) bot_le bot_le
    rw [Subgroup.relIndex_subgroupOf inf_le_right, Subgroup.relIndex_bot_left,
      Subgroup.relIndex_bot_left, inf_eq_right.mpr (Subgroup.ker_le_comap π Y),
      Subgroup.map_comap_eq_self_of_surjective R.rightHom_surjective, hker] at h
    have hy : Nat.card Y = Q.relIndex J.val :=
      (Subgroup.card_mapSubgroup (e J) ed).trans (he J)
    exact h.trans (congrArg (q * ·) hy)
  refine ⟨X, inferInstance, inferInstance, inferInstance, ψ', iΔ, hsize, ?_⟩
  intro w
  let yes (r : ℕ) := if q ∣ r then w r else 0
  let no (r : ℕ) := if q ∣ r then 0 else w r
  have hub := prime_layer_weighted_interval_le_separated H N hq hrel hc w
  have hyes := weighted_sum_le_of_rank_embedding up
    (fun J => w (q * Q.relIndex J.val)) (fun J => yes (Nat.card J)) (fun J => by
      rw [hup]
      exact (if_pos (dvd_mul_right q (Q.relIndex J.val))).symm.le)
  have hno := weighted_sum_le_of_rank_embedding pad
    (fun J => no (Nat.card J)) (fun J => no (Nat.card J)) (fun J => by rw [hpad])
  have h' := hub.trans (Nat.add_le_add hyes ((hlocal no).trans hno))
  rw [← Finset.sum_add_distrib] at h'
  refine h'.trans_eq (Finset.sum_congr rfl ?_)
  intro J _
  by_cases h : q ∣ Nat.card J <;> simp [yes, no, h] <;> rfl

/-- If `p` does not divide `q - 1`, every action of an elementary abelian
`p`-group on a cyclic group of order `q` is trivial. -/
theorem elementary_coprime_action_eq_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {V : Type*} [AddCommGroup V] [Finite V] [Module (ZMod p) V] (hp : ¬ p ∣ q - 1)
    (ψ : Multiplicative V →* MulAut (Multiplicative (ZMod q))) : ψ = 1 := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let ρ := linearizeZModAction q ψ
  have hd := ρ.ker.index_dvd_card
  rw [Subgroup.index_ker] at hd
  change Nat.card ρ.range ∣ Nat.card V at hd
  rw [Nat.card_eq_fintype_card (α := V), Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at hd
  have hc := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp).pow_left (Module.finrank (ZMod p) V)
  have he := Nat.eq_one_of_dvd_coprimes hc hd (prime_scalar_image_dvd_units ρ)
  have hρ := MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp he)
  apply MonoidHom.ext
  intro x
  have hx : ρ x = 1 := DFunLike.congr_fun hρ x
  exact (linearizeZModAction_eq_one ψ x).mp hx

open Classical in
/-- If the repeated prime cannot act on the coprime line, the abelian normal
layer model can instead be chosen with any prescribed scalar complement. -/
theorem lift_abelian_prime_layer_to_prime_complement {G : Type} [Group G] [Finite G]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (hp : ¬ p ∣ q - 1)
    (H N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hrel : H.relIndex N = q) {a : ℕ} (hi : H.index = p ^ a * q)
    [Fintype {K : Subgroup G // H ≤ K}]
    (χ : Multiplicative (ZMod q) →* (ZMod p)ˣ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Finite V) (_ : Module (ZMod p) V),
      let Δ := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] Multiplicative (ZMod q)
      ∃ _ : Fintype (Subgroup Δ), Nat.card Δ = H.index ∧
        ∀ w : ℕ → ℕ, (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
          ∑ K : Subgroup Δ, w (Nat.card K) := by
  classical
  obtain ⟨V, _, _, _, ψ, i, hs, hw⟩ := lift_abelian_prime_layer_over_prime_power hpq H N hrel hi
  have hψ := elementary_coprime_action_eq_one hp ψ
  subst ψ
  let T := Multiplicative (ZMod q)
  let A := Multiplicative V
  let P := T ⋊[1] A
  let Δ := A ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
  let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype (Subgroup Δ) := Fintype.ofFinite _
  let : Fintype (Subgroup (A × T)) := Fintype.ofFinite _
  let e : P ≃* A × T := SemidirectProduct.mulEquivProd.trans MulEquiv.prodComm
  have hc : p.Coprime (Nat.card T) := by
    change p.Coprime (Nat.card (ZMod q))
    rw [Nat.card_eq_fintype_card, ZMod.card]
    exact (Nat.coprime_primes Fact.out Fact.out).mpr hpq
  obtain ⟨d, hd⟩ := scalar_semidirect_subgroup_rank_embedding (V := V) χ hc
  have hsize : Nat.card Δ = H.index :=
    (Nat.card_congr SemidirectProduct.equivProd).trans ((Nat.card_congr e.toEquiv).symm.trans hs)
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, hsize, ?_⟩
  intro w
  have hh := weighted_sum_le_of_rank_embedding d
    (fun J => w (Nat.card J)) (fun J => w (Nat.card J)) (fun J => by rw [hd])
  exact ((hw w).trans_eq (weighted_subgroup_sum_mulEquiv e w)).trans hh

/-- The order-matched subgroup comparison at index `p^a q` whenever an
abelian normal layer has relative index `q`. -/
theorem two_prime_interval_comparison_of_abelian_layer {G : Type} [Group G] [Finite G]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (H N : Subgroup G) [N.Normal] [IsMulCommutative N]
    (hrel : H.relIndex N = q) {a : ℕ} (hi : H.index = p ^ a * q) :
    ∃ (Δ : Type) (_ : Group Δ), Nat.card Δ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Δ) := by
  classical
  let : Fintype {K : Subgroup G // H ≤ K} := Fintype.ofFinite _
  obtain ⟨V, _, _, _, ψ, _, hs, hw⟩ := lift_abelian_prime_layer_over_prime_power hpq H N hrel hi
  let Δ := Multiplicative (ZMod q) ⋊[ψ] Multiplicative V
  refine ⟨Δ, inferInstance, hs, ?_⟩
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Nat.card_eq_fintype_card, Nat.cast_id] using hw (fun _ => 1)

/-- A two-prime tower whose terminal normal layer is abelian of relative
index `q`, possibly with a nonnormal bottom intersection. -/
abbrev HasTwoPrimeAbelianLayerTower (p q : ℕ) {G : Type*} [Group G] : ℕ → Subgroup G → Prop :=
  HasTwoPrimeLayerTowerEnding p q (fun H N => IsMulCommutative N ∧ H.relIndex N = q)

open Classical in
/-- Contained layers and avoided cyclic p-layers can be placed above the
abelian terminal case while preserving all relative-rank bounds. -/
theorem two_prime_abelian_tower_weighted_comparison {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {G : Type} [Group G] [Finite G]
    (H : Subgroup G) [Fintype {K : Subgroup G // H ≤ K}]
    {a : ℕ} (hi : H.index = p ^ a * q) (n : ℕ) (ht : HasTwoPrimeAbelianLayerTower p q n H) :
    ∃ (Δ : Type) (_ : Group Δ) (_ : Fintype (Subgroup Δ)), Nat.card Δ = H.index ∧
      ∀ w : ℕ → ℕ, (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
        ∑ K : Subgroup Δ, w (Nat.card K) := by
  classical
  by_cases h : q ∣ p - 1
  · have hp := prime_not_dvd_pred_of_dvd_pred Fact.out Fact.out h
    obtain ⟨χ, hχ⟩ := exists_prime_complement_character (p := p) (q := q)
    have hModel := two_prime_tower_prime_complement_ending hpq χ hχ
      (fun H N => IsMulCommutative N ∧ H.relIndex N = q)
      (by
        intro G _ _ H N _ _ a hi ht
        let : IsMulCommutative N := ht.1
        exact lift_abelian_prime_layer_to_prime_complement hpq hp H N ht.2 hi χ)
      H hi n ht
    obtain ⟨V, _, _, _, ft, hs, hw⟩ := hModel
    exact ⟨_, inferInstance, ft, hs, hw⟩
  · have hModel := two_prime_tower_coprime_by_elementary_ending hpq h
      (fun H N => IsMulCommutative N ∧ H.relIndex N = q)
      (by
        intro G _ _ H N _ _ a hi ht
        let : IsMulCommutative N := ht.1
        exact lift_abelian_prime_layer_over_prime_power hpq H N ht.2 hi)
      H hi n ht
    obtain ⟨V, _, _, _, ψ, ft, hs, hw⟩ := hModel
    exact ⟨_, inferInstance, ft, hs, hw⟩

/-- The order-matched subgroup comparison follows for a two-prime tower
with an abelian terminal layer. -/
theorem two_prime_interval_comparison_of_abelian_tower {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {G : Type} [Group G] [Finite G] (H : Subgroup G)
    {a : ℕ} (hi : H.index = p ^ a * q) (n : ℕ) (ht : HasTwoPrimeAbelianLayerTower p q n H) :
    ∃ (Δ : Type) (_ : Group Δ), Nat.card Δ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Δ) := by
  classical
  let : Fintype {K : Subgroup G // H ≤ K} := Fintype.ofFinite _
  obtain ⟨Δ, _, _, hs, hw⟩ := two_prime_abelian_tower_weighted_comparison hpq H hi n ht
  refine ⟨Δ, inferInstance, hs, ?_⟩
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Nat.card_eq_fintype_card, Nat.cast_id] using hw (fun _ => 1)

end LeftToSolve.MO242299
