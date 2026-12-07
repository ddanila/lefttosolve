import ProjectedFiberComparison
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

namespace LeftToSolve.MO242299

/-- The order of the automorphism group of a prime-field vector space,
expressed by its dimension. -/
theorem card_prime_linearAut {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Finite V] [Module (ZMod p) V] :
    let n := Module.finrank (ZMod p) V
    Nat.card (V ≃ₗ[ZMod p] V) = ∏ i : Fin n, (p ^ n - p ^ i.val) := by
  let F := ZMod p
  let e := (Matrix.GeneralLinearGroup.toLin' (Module.finBasis F V)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F V)
  change Nat.card (V ≃ₗ[F] V) = _
  rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field, ZMod.card]

/-- In a dimension below the first positive exponent with
`q ∣ p ^ i - 1`, the linear automorphism group has order prime to `q`. -/
theorem prime_not_dvd_linearAut_card_of_small_degree {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {V : Type*} [AddCommGroup V] [Finite V] [Module (ZMod p) V] (hc : p.Coprime q)
    (hsmall : ∀ i, 0 < i → i ≤ Module.finrank (ZMod p) V → ¬ q ∣ p ^ i - 1) :
    ¬ q ∣ Nat.card (V ≃ₗ[ZMod p] V) := by
  let F := ZMod p
  let n := Module.finrank F V
  have hq : q.Prime := Fact.out
  rw [card_prime_linearAut]
  intro hd
  obtain ⟨i, _, hi⟩ := (hq.prime.dvd_finsetProd_iff (fun i : Fin n => p ^ n - p ^ i.val)).mp hd
  have he : p ^ n - p ^ i.val = p ^ i.val * (p ^ (n - i.val) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le i.isLt.le]
  rw [he] at hi
  rcases hq.dvd_mul.mp hi with hi | hi
  · exact (hq.coprime_iff_not_dvd.mp hc.symm) (hq.dvd_of_dvd_pow hi)
  · exact hsmall (n - i.val) (Nat.sub_pos_of_lt i.isLt) (Nat.sub_le _ _) hi

/-- The order bound on the automorphism group forces every action of
the coprime prime-power group to be trivial. -/
theorem pgroup_linear_action_eq_one_of_small_degree {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Finite V] {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (hsmall : ∀ i, 0 < i → i ≤ Module.finrank (ZMod p) V → ¬ q ∣ p ^ i - 1)
    (ρ : G →* V ≃ₗ[ZMod p] V) : ρ = 1 := by
  let : Finite (V ≃ₗ[ZMod p] V) := Finite.of_injective
    (fun e : V ≃ₗ[ZMod p] V => (e : V → V)) DFunLike.coe_injective
  have h := hG.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  obtain ⟨b, hb⟩ := h.exists_card_eq
  have hq := prime_not_dvd_linearAut_card_of_small_degree hc hsmall
  have hn : b = 0 := by
    by_contra hb0
    exact hq ((hb.symm ▸ dvd_pow_self q hb0).trans ρ.range.card_subgroup_dvd_card)
  apply MonoidHom.range_eq_bot_iff.mp
  apply Subgroup.card_eq_one.mp
  rw [hb, hn, pow_zero]

private theorem finrank_quotient_le_of_le {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] {L D : Submodule F V} (h : L ≤ D) :
    Module.finrank F (V ⧸ D) ≤ Module.finrank F (V ⧸ L) := by
  have hh := (D.map L.mkQ).finrank_quotient_add_finrank
  rw [(Submodule.quotientQuotientEquivQuotient L D h).finrank_eq] at hh
  omega

set_option maxHeartbeats 1300000 in
/-- In small relative kernel dimension, every coefficient quotient in
the split interval has trivial projected action. The direct product
therefore compares at every relative index. -/
theorem split_prime_power_projected_comparison_of_small_degree {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p q a : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hG : IsPGroup q G) (hi : Y.index = q ^ a) (hc : p.Coprime q)
    (hsmall : ∀ i, 0 < i → i ≤ Module.finrank (ZMod p) (V ⧸ L) → ¬ q ∣ p ^ i - 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let Q := Multiplicative (Fin a → ZMod q)
  have hQ : Nat.card Q = Y.index := by
    change Nat.card (Fin a → ZMod q) = Y.index
    rw [hi, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card]
  obtain ⟨e, he⟩ := prime_power_interval_rank_embedding Y hi
  refine split_interval_embedding_of_sections Y ρ L hL hQ e he ?_
  refine split_interval_sections_of_multiplicity_one Y ρ L hL
    (relIndex_cast_ne_zero_of_coprime_prime_power Y hi hc) ?_
  intro z
  let F := ZMod p
  let J := z.val.1
  let D := z.val.2
  let hD (j : J) := z.property.2.2 j.val j.property
  let τ := quotientModuleAction (ρ.comp J.subtype) D hD
  let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
  have hn : Module.finrank F (V ⧸ D) ≤ Module.finrank F (V ⧸ L) :=
    finrank_quotient_le_of_le z.property.2.1
  have hτ : τ = 1 :=
    pgroup_linear_action_eq_one_of_small_degree (hG.to_subgroup J) hc
      (fun i hpos hi' => hsmall i hpos (hi'.trans hn)) τ
  let A := linear_fixed_submodule (Y.subgroupOf J) τ
  have hU : (linear_fixed_submodule ⊤ τ).comap A.subtype = ⊤ := by
    have hb : linear_fixed_submodule ⊤ τ = ⊤ := by
      rw [hτ]
      exact top_unique fun _ _ _ _ => rfl
    rw [hb, Submodule.comap_top]
  change Nat.card (A ⧸ (linear_fixed_submodule ⊤ τ).comap A.subtype) = 1
  rw [hU, Nat.card_unique]

/-- The small relative degree criterion survives Sylow restriction and
compares the original interval. -/
theorem coprime_prime_power_comparison_of_small_degree {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hsmall :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      ∀ i, 0 < i → i ≤ Module.finrank (ZMod p) (V ⧸ L) → ¬ q ∣ p ^ i - 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let P : Sylow q G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  obtain ⟨hL, hidx, e, he⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨hcard, f, hf⟩ :=
    split_prime_power_projected_comparison_of_small_degree Y ρ L hL P.isPGroup' hy hc hsmall
  exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance,
    hcard.trans hidx, e.trans f, fun K => (hf (e K)).trans (he K)⟩

/-- The arithmetic condition on the small degree follows from a bound
by the multiplicative order of the coefficient prime modulo `q`. -/
theorem prime_not_dvd_pow_sub_one_of_lt_order {p q d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hd : d < orderOf (p : ZMod q)) :
    ∀ i, 0 < i → i ≤ d → ¬ q ∣ p ^ i - 1 := by
  intro i hi hid h
  have hp : p.Prime := Fact.out
  have hpos : 1 ≤ p ^ i := Nat.one_le_pow i p hp.pos
  have hh := (ZMod.natCast_eq_zero_iff (p ^ i - 1) q).mpr h
  rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hh
  exact (not_le_of_gt hd) ((Nat.le_of_dvd hi (orderOf_dvd_iff_pow_eq_one.mpr hh)).trans hid)

/-- The divisibility condition is equivalent to divisibility by the
multiplicative order modulo the projected prime. -/
theorem prime_dvd_pow_sub_one_iff_order_dvd {p q i : ℕ} [Fact p.Prime] [Fact q.Prime] :
    q ∣ p ^ i - 1 ↔ orderOf (p : ZMod q) ∣ i := by
  have hp : p.Prime := Fact.out
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow i p hp.pos), Nat.cast_pow,
    Nat.cast_one, sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

/-- Below twice the multiplicative order, only one factor in the
linear automorphism order can contribute the projected prime. -/
theorem prime_sq_not_dvd_linearAut_card_of_lt_two_order {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {V : Type*} [AddCommGroup V] [Finite V] [Module (ZMod p) V] (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1) :
    ¬ q ^ 2 ∣ Nat.card (V ≃ₗ[ZMod p] V) := by
  classical
  let n := Module.finrank (ZMod p) V
  let m := orderOf (p : ZMod q)
  let f (i : Fin n) := p ^ n - p ^ i.val
  have hq : q.Prime := Fact.out
  have hqnp := hq.coprime_iff_not_dvd.mp hc.symm
  have hnm : n < 2 * m := hd
  rw [card_prime_linearAut]
  change ¬ q ^ 2 ∣ ∏ i : Fin n, f i
  have hfac (i : Fin n) : f i = p ^ i.val * (p ^ (n - i.val) - 1) := by
    dsimp [f]
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le i.isLt.le]
  have hsingle (i : Fin n) (hi : q ∣ f i) : n - i.val = m := by
    rw [hfac i] at hi
    have hh := (hq.dvd_mul.mp hi).resolve_left (fun h => hqnp (hq.dvd_of_dvd_pow h))
    obtain ⟨k, hk⟩ := (prime_dvd_pow_sub_one_iff_order_dvd.mp hh : m ∣ n - i.val)
    have hk0 : k ≠ 0 := by
      intro he
      simp only [he, mul_zero] at hk
      exact (Nat.ne_of_gt (Nat.sub_pos_of_lt i.isLt)) hk
    have hk1 : k = 1 := by
      by_contra he
      have hh := Nat.mul_le_mul_left m (show 2 ≤ k by omega)
      rw [← hk, Nat.mul_comm m 2] at hh
      omega
    simpa [hk1] using hk
  by_cases hn : n < m
  · intro h
    have hd' : q ∣ ∏ i : Fin n, f i := (dvd_pow_self q (by decide : 2 ≠ 0)).trans h
    obtain ⟨i, _, hi⟩ := (hq.prime.dvd_finsetProd_iff f).mp hd'
    have hh := hsingle i hi
    omega
  · let i₀ : Fin n := ⟨n - m, by omega⟩
    let rest := ∏ i ∈ (Finset.univ : Finset (Fin n)).erase i₀, f i
    have hrest : ¬ q ∣ rest := by
      intro hh
      obtain ⟨i, hi, hfi⟩ := (hq.prime.dvd_finsetProd_iff f).mp hh
      have he := hsingle i hfi
      have hii : i = i₀ := Fin.ext (by change i.val = n - m; omega)
      exact (Finset.mem_erase.mp hi).1 hii
    intro hh
    have hprod : rest * f i₀ = ∏ i : Fin n, f i :=
      Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i₀)
    rw [← hprod] at hh
    have hfi := ((hq.coprime_iff_not_dvd.mpr hrest).pow_left 2).dvd_of_dvd_mul_left hh
    have hi₀ : n - i₀.val = m := by change n - (n - m) = m; omega
    rw [hfac i₀, hi₀] at hfi
    exact hval ((hc.symm.pow 2 i₀.val).dvd_of_dvd_mul_left hfi)

/-- In this degree range, the image of a prime-power linear action is
trivial or has order the projected prime. -/
theorem pgroup_linear_action_card_eq_one_or_prime_of_lt_two_order {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (ρ : G →* V ≃ₗ[ZMod p] V) : Nat.card ρ.range = 1 ∨ Nat.card ρ.range = q := by
  let : Finite (V ≃ₗ[ZMod p] V) := Finite.of_injective
    (fun e : V ≃ₗ[ZMod p] V => (e : V → V)) DFunLike.coe_injective
  obtain ⟨b, hb⟩ := (hG.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective).exists_card_eq
  have hb' : b ≤ 1 := by
    by_contra hh
    have hdiv : q ^ 2 ∣ q ^ b := Nat.pow_dvd_pow q (show 2 ≤ b by omega)
    exact prime_sq_not_dvd_linearAut_card_of_lt_two_order hc hd hval
      ((hb.symm ▸ hdiv).trans ρ.range.card_subgroup_dvd_card)
  have he : b = 0 ∨ b = 1 := by omega
  rw [hb]
  rcases he with h | h
  · left
    rw [h, pow_zero]
  · right
    rw [h, pow_one]

/-- The nonfixed summand of a prime-power action has dimension divisible
by the multiplicative order of the coefficient prime. -/
theorem order_dvd_finrank_averaging_kernel {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Finite V] {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0) :
    orderOf (p : ZMod q) ∣ Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker := by
  let F := ZMod p
  let U := (subgroup_average (⊤ : Subgroup G) ρ).ker
  have hU (g : G) (v : U) : ρ g v.val ∈ U := by
    change subgroup_average (⊤ : Subgroup G) ρ (ρ g v.val) = 0
    rw [← subgroup_average_commutes, show subgroup_average (⊤ : Subgroup G) ρ v.val = 0 from v.property, map_zero]
  let : MulAction G U :=
    { smul := fun g v => ⟨ρ g v.val, hU g v⟩
      one_smul := fun v => Subtype.ext (by change ρ 1 v.val = v.val; rw [map_one]; rfl)
      mul_smul := fun g h v => Subtype.ext (by
        change ρ (g * h) v.val = ρ g (ρ h v.val)
        rw [map_mul, LinearEquiv.mul_apply]) }
  let A := MulAction.fixedPoints G U
  have hz (x : A) : x.val = 0 := by
    apply Subtype.ext
    have hh := subgroup_average_eq_self_of_fixed (⊤ : Subgroup G) ρ hr x.val.val
      (fun y => congrArg Subtype.val (x.property y.val))
    exact hh.symm.trans x.val.property
  have hc : Nat.card A = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩, ⟨⟨0, ?_⟩⟩⟩
    intro g
    apply Subtype.ext
    exact (ρ g).map_zero
  have h := hG.card_modEq_card_fixedPoints U
  change Nat.card U ≡ Nat.card A [MOD q] at h
  let : Fintype U := Fintype.ofFinite U
  rw [hc, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at h
  apply prime_dvd_pow_sub_one_iff_order_dvd.mp
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ p (Fact.out : p.Prime).pos)).mp h.symm

set_option maxHeartbeats 1300000 in
/-- In the first active degree range a relative fixed-space quotient
has order one or exactly `p ^ orderOf (p : ZMod q)`. -/
theorem relative_fixed_quotient_card_of_lt_two_order {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (hd : Module.finrank (ZMod p) V < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1) :
    let A := linear_fixed_submodule Y ρ
    let U := (linear_fixed_submodule ⊤ ρ).comap A.subtype
    Nat.card (A ⧸ U) = 1 ∨ Nat.card (A ⧸ U) = p ^ orderOf (p : ZMod q) := by
  let F := ZMod p
  let A := linear_fixed_submodule Y ρ
  let B := linear_fixed_submodule ⊤ ρ
  let U := B.comap A.subtype
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  let m := orderOf (p : ZMod q)
  let : Finite (V ≃ₗ[F] V) := Finite.of_injective
    (fun e : V ≃ₗ[F] V => (e : V → V)) DFunLike.coe_injective
  have hmap : Y.map ρ ≤ ρ.range := by
    rintro g ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  have hord : Y.map ρ = ⊥ ∨ Y.map ρ = ρ.range := by
    rcases pgroup_linear_action_card_eq_one_or_prime_of_lt_two_order hG hc hd hval ρ with h | h
    · exact Or.inl (le_antisymm (hmap.trans (Subgroup.card_eq_one.mp h).le) bot_le)
    · have hdiv := Subgroup.card_dvd_of_le hmap
      rw [h] at hdiv
      rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp hdiv with h1 | hq
      · exact Or.inl (Subgroup.card_eq_one.mp h1)
      · exact Or.inr (Subgroup.eq_of_le_of_card_ge hmap (h.trans hq.symm).le)
  rcases hord with htriv | hfull
  · have hA : A = ⊤ := by
      apply top_unique
      intro v _ y hy
      have hh : ρ y ∈ Y.map ρ := ⟨y, hy, rfl⟩
      rw [htriv, Subgroup.mem_bot] at hh
      rw [hh]
      rfl
    have hBA : B ≤ A := hA.symm ▸ le_top
    have hU : Module.finrank F U = Module.finrank F B :=
      (Submodule.comapSubtypeEquivOfLe hBA).finrank_eq
    have hAv : Module.finrank F A = Module.finrank F V := by rw [hA, finrank_top]
    have hi (x : V) :
        subgroup_average (⊤ : Subgroup G) ρ (subgroup_average (⊤ : Subgroup G) ρ x) =
          subgroup_average (⊤ : Subgroup G) ρ x :=
      subgroup_average_eq_self_of_fixed _ ρ hr _ (subgroup_average_fixed _ ρ x)
    have hV := finrank_preserved_idempotent (subgroup_average (⊤ : Subgroup G) ρ) hi
      (⊤ : Submodule F V) (fun _ _ => Submodule.mem_top)
    rw [finrank_top F V, top_inf_eq, top_inf_eq, subgroup_average_range ⊤ ρ hr] at hV
    change Module.finrank F V = Module.finrank F B + Module.finrank F W at hV
    have hh := U.finrank_quotient_add_finrank
    rw [hU, hAv] at hh
    have he : Module.finrank (ZMod p) (A ⧸ U) = Module.finrank (ZMod p) W := by
      dsimp [F] at hh hV
      omega
    obtain ⟨b, hb⟩ := order_dvd_finrank_averaging_kernel hG ρ hr
    change Module.finrank (ZMod p) W = m * b at hb
    have hb' : b ≤ 1 := by
      by_contra hb₂
      have hn := Nat.mul_le_mul_left m (show 2 ≤ b by omega)
      rw [← hb, Nat.mul_comm m 2] at hn
      have hw : Module.finrank F W ≤ Module.finrank F V := Submodule.finrank_le _
      exact (not_le_of_gt hd) (hn.trans hw)
    have hb01 : b = 0 ∨ b = 1 := by omega
    let : Finite (A ⧸ U) := Finite.of_surjective U.mkQ U.mkQ_surjective
    let : Fintype (A ⧸ U) := Fintype.ofFinite _
    change Nat.card (A ⧸ U) = 1 ∨ Nat.card (A ⧸ U) = p ^ m
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, he, hb]
    rcases hb01 with h | h
    · left
      rw [h, mul_zero, pow_zero]
    · right
      rw [h, mul_one]
  · have hAB : A = B := by
      apply le_antisymm _ (fun _ h g _ => h g (Subgroup.mem_top g))
      intro v hv g _
      have hh : ρ g ∈ Y.map ρ := hfull.symm ▸ (show ρ g ∈ ρ.range from ⟨g, rfl⟩)
      obtain ⟨y, hy, he⟩ := hh
      rw [← he]
      exact hv y hy
    have ht : U = ⊤ := by
      change B.comap A.subtype = ⊤
      rw [← hAB, Submodule.comap_subtype_self]
    left
    change Nat.card (A ⧸ U) = 1
    rw [ht, Nat.card_unique]

/-- Each overgroup fiber in the first active relative degree range has
one of the two multiplicities, even for a nonnormal bottom projection. -/
theorem splitCoordinateMultiplicity_one_or_prime_power_of_lt_two_order {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (z : SplitIntervalCoordinates Y ρ L) :
    splitCoordinateMultiplicity Y ρ L z = 1 ∨
      splitCoordinateMultiplicity Y ρ L z = p ^ orderOf (p : ZMod q) := by
  let J := z.val.1
  let D := z.val.2
  let hD (j : J) := z.property.2.2 j.val j.property
  let τ := quotientModuleAction (ρ.comp J.subtype) D hD
  let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  have hJ := hG.to_subgroup J
  exact relative_fixed_quotient_card_of_lt_two_order hJ hc (Y.subgroupOf J) τ
    (pgroup_subgroup_card_cast_ne_zero hJ hc ⊤)
    ((finrank_quotient_le_of_le z.property.2.1).trans_lt hd) hval

end LeftToSolve.MO242299
