import ProjectedFiberComparison
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.LittleWedderburn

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

/-- In the first active dimension, the only factor in the general linear
group order divisible by the projected prime is the finite-field unit order. -/
theorem factorization_card_linearAut_at_exact_degree {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {V : Type*} [AddCommGroup V] [Finite V] [Module (ZMod p) V] (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V = orderOf (p : ZMod q)) :
    (Nat.card (V ≃ₗ[ZMod p] V)).factorization q =
      (p ^ orderOf (p : ZMod q) - 1).factorization q := by
  classical
  let m := orderOf (p : ZMod q)
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hqp := hq.coprime_iff_not_dvd.mp hc.symm
  have hp0 : (p : ZMod q) ≠ 0 := fun h => hqp ((ZMod.natCast_eq_zero_iff p q).mp h)
  have hm : 0 < m := (isUnit_iff_ne_zero.mpr hp0).isOfFinOrder.orderOf_pos
  let j : Fin m := ⟨0, hm⟩
  let f (i : Fin m) := p ^ m - p ^ i.val
  let R := ∏ i ∈ (Finset.univ : Finset (Fin m)).erase j, f i
  have hR : ¬ q ∣ R := by
    intro h
    obtain ⟨i, hi, hfi⟩ := (hq.prime.dvd_finsetProd_iff f).mp h
    have hne : 0 < i.val := by
      by_contra! h
      exact (Finset.mem_erase.mp hi).1 (Fin.ext (by change i.val = 0; omega))
    have hfac : f i = p ^ i.val * (p ^ (m - i.val) - 1) := by
      dsimp [f]
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le i.isLt.le]
    rw [hfac] at hfi
    exact prime_not_dvd_pow_sub_one_of_lt_order (show m - i.val < m by omega)
      (m - i.val) (by omega) le_rfl
      ((hq.dvd_mul.mp hfi).resolve_left (fun h => hqp (hq.dvd_of_dvd_pow h)))
  have hj : f j = p ^ m - 1 := by simp [f, j]
  have hU : p ^ m - 1 ≠ 0 := by
    have h := Nat.pow_lt_pow_right hp.one_lt hm
    simp only [pow_zero] at h
    omega
  rw [card_prime_linearAut, hd]
  change (∏ i : Fin m, f i).factorization q = _
  rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ j), hj]
  change (R * (p ^ m - 1)).factorization q = _
  have hR0 : R ≠ 0 := fun h => hR (by rw [h]; exact dvd_zero q)
  rw [Nat.factorization_mul hR0 hU,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hR, zero_add]

/-- For multiplicative order two, the projected-prime part of the
four-dimensional linear group order comes from two copies of the
degree-two field unit order. -/
theorem factorization_card_linearAut_four_of_order_two {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {V : Type*} [AddCommGroup V] [Finite V] [Module (ZMod p) V] (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V = 4) (hm : orderOf (p : ZMod q) = 2) :
    (Nat.card (V ≃ₗ[ZMod p] V)).factorization q = ((p ^ 2 - 1) ^ 2).factorization q := by
  let hp : p.Prime := Fact.out
  let hq : q.Prime := Fact.out
  have hqp := hq.coprime_iff_not_dvd.mp hc.symm
  have hp0 : (p : ZMod q) ≠ 0 := fun h => hqp ((ZMod.natCast_eq_zero_iff p q).mp h)
  have hq₂ : ¬ q ∣ 2 := by
    intro h
    have hh := Nat.le_of_dvd (by decide : 0 < 2) h
    have hdiv := ZMod.orderOf_dvd_card_sub_one hp0
    rw [hm, show q - 1 = 1 by have := hq.two_le; omega] at hdiv
    exact (by decide : ¬ 2 ∣ 1) hdiv
  have hdiv : q ∣ p ^ 2 - 1 := prime_dvd_pow_sub_one_iff_order_dvd.mpr (hm ▸ dvd_rfl)
  have hpow : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  have hsum : ¬ q ∣ p ^ 2 + 1 := by
    intro h
    have hh := Nat.dvd_sub h hdiv
    have he : p ^ 2 + 1 - (p ^ 2 - 1) = 2 := by omega
    exact hq₂ (he ▸ hh)
  have hodd (i : ℕ) (h : i = 1 ∨ i = 3) : ¬ q ∣ p ^ i - 1 := by
    rw [prime_dvd_pow_sub_one_iff_order_dvd, hm]
    rcases h with rfl | rfl <;> decide
  have hfactor (i : ℕ) (hi : i ≤ 4) :
      p ^ 4 - p ^ i = p ^ i * (p ^ (4 - i) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hi]
  have hmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      (x * y).factorization q = x.factorization q + y.factorization q := by
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
  have hn {i : ℕ} (h : 0 < i) : p ^ i - 1 ≠ 0 :=
    (Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt h.ne')).ne'
  have hf (i : ℕ) (hi : i < 4) :
      (p ^ 4 - p ^ i).factorization q = (p ^ (4 - i) - 1).factorization q := by
    rw [hfactor i hi.le, hmul (pow_ne_zero _ hp.ne_zero) (hn (by omega)),
      Nat.factorization_eq_zero_of_not_dvd (fun h => hqp (hq.dvd_of_dvd_pow h)), zero_add]
  have hg (i : ℕ) (hi : i < 4) : p ^ 4 - p ^ i ≠ 0 := by
    rw [hfactor i hi.le]
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (hn (by omega))
  have h4 : p ^ 4 - 1 = (p ^ 2 - 1) * (p ^ 2 + 1) := by
    have he : p ^ 4 = p ^ 2 * p ^ 2 := by rw [← pow_add]
    rw [he, Nat.mul_sub_right_distrib, mul_add, mul_one, one_mul]
    omega
  have h4f : (p ^ 4 - 1).factorization q = (p ^ 2 - 1).factorization q := by
    rw [h4, hmul (hn (by decide)) (by omega), Nat.factorization_eq_zero_of_not_dvd hsum, add_zero]
  have h1f := Nat.factorization_eq_zero_of_not_dvd (hodd 1 (Or.inl rfl))
  have h3f := Nat.factorization_eq_zero_of_not_dvd (hodd 3 (Or.inr rfl))
  rw [card_prime_linearAut, hd]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_zero, mul_one]
  change ((p ^ 4 - p ^ 0) * ((p ^ 4 - p ^ 1) * ((p ^ 4 - p ^ 2) * (p ^ 4 - p ^ 3)))).factorization q = _
  rw [hmul (hg 0 (by decide)) (mul_ne_zero (hg 1 (by decide)) (mul_ne_zero (hg 2 (by decide)) (hg 3 (by decide)))),
    hmul (hg 1 (by decide)) (mul_ne_zero (hg 2 (by decide)) (hg 3 (by decide))),
    hmul (hg 2 (by decide)) (hg 3 (by decide)),
    hf 0 (by decide), hf 1 (by decide), hf 2 (by decide), hf 3 (by decide)]
  change (p ^ 4 - 1).factorization q + ((p ^ 3 - 1).factorization q +
    ((p ^ 2 - 1).factorization q + (p ^ 1 - 1).factorization q)) = _
  rw [h4f, h1f, h3f, zero_add, add_zero, pow_two (p ^ 2 - 1), hmul (hn (by decide)) (hn (by decide))]

/-- A unit of an extension field acts linearly over the coefficient
field by scalar multiplication. -/
noncomputable def extensionFieldUnitAction (F K V : Type*)
    [Field F] [Field K] [Algebra F K] [AddCommGroup V]
    [Module F V] [Module K V] [IsScalarTower F K V] :
    Kˣ →* (V ≃ₗ[F] V) where
  toFun u := (LinearEquiv.smulOfUnit (M := V) u).restrictScalars F
  map_one' := by
    ext x
    change (1 : Kˣ) • x = x
    exact one_smul _ _
  map_mul' u v := by
    ext x
    change (u * v) • x = u • v • x
    rw [mul_smul]

set_option maxHeartbeats 1300000 in
/-- If two field-unit factors account for the Sylow order, an action
of the projected prime-power group is conjugate to independent scalars. -/
theorem exists_two_scalar_characters_of_factorization {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod p) K]
    (hG : IsPGroup q G) (hd : Module.finrank (ZMod p) V =
      2 * Module.finrank (ZMod p) K)
    (hfactors : (Nat.card (V ≃ₗ[ZMod p] V)).factorization q = ((Nat.card K - 1) ^ 2).factorization q)
    (ρ : G →* V ≃ₗ[ZMod p] V) :
    ∃ (e : V ≃ₗ[ZMod p] (K × K)) (χ₁ χ₂ : G →* Kˣ),
      ∀ g v, e (ρ g v) = ((χ₁ g : K) * (e v).1, (χ₂ g : K) * (e v).2) := by
  let F := ZMod p
  let H := Kˣ × Kˣ
  let A := V ≃ₗ[F] V
  have he : Module.finrank F (K × K) = 2 * Module.finrank F K := by
    rw [Module.finrank_prod, two_mul]
  let e : V ≃ₗ[F] (K × K) := LinearEquiv.ofFinrankEq _ _ (hd.trans he.symm)
  let a := extensionFieldUnitAction F K K
  let f : H →* A :=
    { toFun := fun u => (e.trans ((a u.1).prodCongr (a u.2))).trans e.symm
      map_one' := by
        ext v
        change e.symm (a 1 (e v).1, a 1 (e v).2) = v
        rw [map_one]
        exact e.symm_apply_apply v
      map_mul' := by
        intro u v
        ext x
        change e.symm (a (u.1 * v.1) (e x).1, a (u.2 * v.2) (e x).2) =
          e.symm (a u.1 (e (e.symm (a v.1 (e x).1, a v.2 (e x).2))).1,
            a u.2 (e (e.symm (a v.1 (e x).1, a v.2 (e x).2))).2)
        rw [e.apply_symm_apply, map_mul, map_mul]
        rfl }
  have hf : Function.Injective f := by
    intro x y heq
    apply Prod.ext
    · apply Units.ext
      have hh := DFunLike.congr_fun heq (e.symm (1, 0))
      change e.symm ((x.1 : K) * (e (e.symm (1, 0))).1, (x.2 : K) * (e (e.symm (1, 0))).2) =
        e.symm ((y.1 : K) * (e (e.symm (1, 0))).1, (y.2 : K) * (e (e.symm (1, 0))).2) at hh
      rw [e.apply_symm_apply] at hh
      simpa only [mul_one] using congrArg Prod.fst (e.symm.injective hh)
    · apply Units.ext
      have hh := DFunLike.congr_fun heq (e.symm (0, 1))
      change e.symm ((x.1 : K) * (e (e.symm (0, 1))).1, (x.2 : K) * (e (e.symm (0, 1))).2) =
        e.symm ((y.1 : K) * (e (e.symm (0, 1))).1, (y.2 : K) * (e (e.symm (0, 1))).2) at hh
      rw [e.apply_symm_apply] at hh
      simpa only [mul_one] using congrArg Prod.snd (e.symm.injective hh)
  let : Finite A := Finite.of_injective (fun a : A => (a : V → V)) DFunLike.coe_injective
  let P : Sylow q H := Classical.choice inferInstance
  let M := (P : Subgroup H).map f
  let eP := (P : Subgroup H).equivMapOfInjective f hf
  have hH : Nat.card H = (Nat.card K - 1) ^ 2 := by
    change Nat.card (Kˣ × Kˣ) = _
    rw [Nat.card_prod, Nat.card_units, pow_two (Nat.card K - 1)]
  have hM : Nat.card M = q ^ (Nat.card A).factorization q := by
    rw [← Nat.card_congr eP.toEquiv, P.card_eq_multiplicity, hH,
      hfactors]
  let S := Sylow.ofCard M hM
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  obtain ⟨T, hT⟩ := (hG.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨c, hconj⟩ := MulAction.exists_smul_eq A T S
  let t : G →* M := ((MulAut.conj c).toMonoidHom.comp ρ).codRestrict M (fun g => by
    have hg : (MulAut.conj c) (ρ g) ∈ ((c • T : Sylow q A) : Subgroup A) := by
      rw [Sylow.coe_subgroup_smul]
      exact Subgroup.smul_mem_pointwise_smul_iff.mpr (hT ⟨g, rfl⟩)
    rw [hconj] at hg
    exact hg)
  let χ := (P : Subgroup H).subtype.comp (eP.symm.toMonoidHom.comp t)
  let χ₁ := (MonoidHom.fst Kˣ Kˣ).comp χ
  let χ₂ := (MonoidHom.snd Kˣ Kˣ).comp χ
  refine ⟨c.trans e, χ₁, χ₂, fun g v => ?_⟩
  have hh : f (χ g) = (MulAut.conj c) (ρ g) :=
    congrArg Subtype.val (eP.apply_symm_apply (t g))
  have hv := DFunLike.congr_fun hh (c v)
  change e.symm ((χ₁ g : K) * (e (c v)).1, (χ₂ g : K) * (e (c v)).2) =
    c (ρ g (c.symm (c v))) at hv
  rw [c.symm_apply_apply] at hv
  change e (c (ρ g v)) = ((χ₁ g : K) * (e (c v)).1, (χ₂ g : K) * (e (c v)).2)
  simpa only [e.apply_symm_apply] using (congrArg e hv).symm

/-- For multiplicative order two in dimension four, both scalar factors
are over the degree-two field. -/
theorem exists_two_scalar_characters_of_four_dimensional_action {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V = 4) (hm : orderOf (p : ZMod q) = 2)
    (ρ : G →* V ≃ₗ[ZMod p] V) :
    let K := GaloisField p 2
    ∃ (e : V ≃ₗ[ZMod p] (K × K)) (χ₁ χ₂ : G →* Kˣ),
      ∀ g v, e (ρ g v) = ((χ₁ g : K) * (e v).1, (χ₂ g : K) * (e v).2) := by
  let K := GaloisField p 2
  have hK : Module.finrank (ZMod p) K = 2 := GaloisField.finrank p (by decide)
  have hcK : Nat.card K = p ^ 2 := GaloisField.card p 2 (by decide)
  refine exists_two_scalar_characters_of_factorization hG (K := K) (by rwa [hK]) ?_ ρ
  rw [hcK]
  exact factorization_card_linearAut_four_of_order_two hc hd hm

/-- For order one and an odd projected prime, the projected-prime
part of the plane automorphism group comes from the two scalar factors. -/
theorem factorization_card_linearAut_two_of_order_one_odd {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {V : Type*} [AddCommGroup V] [Finite V] [Module (ZMod p) V] (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V = 2) (hm : orderOf (p : ZMod q) = 1) (hq₂ : q ≠ 2) :
    (Nat.card (V ≃ₗ[ZMod p] V)).factorization q = ((p - 1) ^ 2).factorization q := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hn : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hdiv : q ∣ p - 1 := by
    simpa only [pow_one] using
      (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr (hm ▸ dvd_rfl)
  have hsum : ¬ q ∣ p + 1 := by
    intro h
    have hh := Nat.dvd_sub h hdiv
    have he : p + 1 - (p - 1) = 2 := by have := hp.two_le; omega
    rw [he] at hh
    exact hq₂ (le_antisymm (Nat.le_of_dvd (by decide) hh) hq.two_le)
  have hqp := hq.coprime_iff_not_dvd.mp hc.symm
  have hf : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    rw [pow_two, Nat.mul_sub_right_distrib, mul_add, mul_one, one_mul]
    omega
  have hg : p ^ 2 - p = p * (p - 1) := by
    rw [pow_two, Nat.mul_sub_left_distrib, mul_one]
  rw [card_prime_linearAut, hd, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change ((p ^ 2 - p ^ 0) * (p ^ 2 - p ^ 1)).factorization q = _
  rw [pow_zero, pow_one, hf, hg, pow_two (p - 1)]
  have hmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      (x * y).factorization q = x.factorization q + y.factorization q := by
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
  have hnp : p + 1 ≠ 0 := by omega
  rw [hmul (mul_ne_zero hn hnp) (mul_ne_zero hp.ne_zero hn), hmul hn hnp, hmul hp.ne_zero hn,
    hmul hn hn, Nat.factorization_eq_zero_of_not_dvd hsum, Nat.factorization_eq_zero_of_not_dvd hqp,
    add_zero, zero_add]

/-- At odd projected prime and order one, every plane action is
conjugate to two prime-field scalar characters. -/
theorem exists_two_scalar_characters_of_two_dimensional_action_odd {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V = 2) (hm : orderOf (p : ZMod q) = 1) (hq₂ : q ≠ 2)
    (ρ : G →* V ≃ₗ[ZMod p] V) :
    let F := ZMod p
    ∃ (e : V ≃ₗ[F] (F × F)) (χ₁ χ₂ : G →* Fˣ),
      ∀ g v, e (ρ g v) = ((χ₁ g : F) * (e v).1, (χ₂ g : F) * (e v).2) := by
  refine exists_two_scalar_characters_of_factorization hG (K := ZMod p)
    (by simpa only [Module.finrank_self, mul_one] using hd) ?_ ρ
  rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card]
  exact factorization_card_linearAut_two_of_order_one_odd hc hd hm hq₂

/-- If the first scalar character of a projection is trivial, that
projection fixes the entire first degree-two summand. -/
theorem two_le_finrank_fixed_of_trivial_first_scalar_character {G V : Type*}
    [Group G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (ρ : G →* V ≃ₗ[ZMod p] V) (J : Subgroup G)
    (e : V ≃ₗ[ZMod p] (GaloisField p 2 × GaloisField p 2))
    (χ₁ χ₂ : G →* (GaloisField p 2)ˣ)
    (he : ∀ g v, e (ρ g v) = ((χ₁ g : GaloisField p 2) * (e v).1, (χ₂ g : GaloisField p 2) * (e v).2))
    (hJ : χ₁.comp J.subtype = 1) :
    2 ≤ Module.finrank (ZMod p) (linear_fixed_submodule J ρ) := by
  let F := ZMod p
  let K := GaloisField p 2
  let U := linear_fixed_submodule J ρ
  let f : K →ₗ[F] V := e.symm.toLinearMap.comp (LinearMap.inl F K K)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst (e.symm.injective h)
  have hU : f.range ≤ U := by
    rintro _ ⟨x, rfl⟩ g hg
    have hh := DFunLike.congr_fun hJ (⟨g, hg⟩ : J)
    change χ₁ g = 1 at hh
    apply e.injective
    rw [he, hh]
    change ((↑(1 : Kˣ) : K) * (e (e.symm (x, 0))).1, (χ₂ g : K) * (e (e.symm (x, 0))).2) =
      e (e.symm (x, 0))
    rw [e.apply_symm_apply]
    simp
  rw [← GaloisField.finrank p (n := 2) (by decide)]
  exact (LinearEquiv.ofInjective f hf).finrank_eq.trans_le (Submodule.finrank_mono hU)

/-- At the first active dimension the projected-prime Sylow of the linear
group is cyclic, from multiplication by units of the degree-m finite field. -/
theorem isCyclic_linear_action_range_at_exact_degree {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V = orderOf (p : ZMod q))
    (ρ : G →* V ≃ₗ[ZMod p] V) : IsCyclic ρ.range := by
  let F := ZMod p
  let m := orderOf (p : ZMod q)
  let K := GaloisField p m
  let A := V ≃ₗ[F] V
  have hp0 : (p : ZMod q) ≠ 0 := fun h =>
    ((Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm) ((ZMod.natCast_eq_zero_iff p q).mp h)
  have hm : m ≠ 0 := (isUnit_iff_ne_zero.mpr hp0).isOfFinOrder.orderOf_pos.ne'
  let e : V ≃ₗ[F] K := LinearEquiv.ofFinrankEq _ _ (hd.trans (GaloisField.finrank p hm).symm)
  let f : Kˣ →* A :=
    { toFun := fun u => (e.trans ((LinearEquiv.smulOfUnit (M := K) u).restrictScalars F)).trans e.symm
      map_one' := by ext v; simp [LinearEquiv.smulOfUnit]
      map_mul' := by
        intro u v
        ext x
        change e.symm ((u * v) • e x) = e.symm (u • e (e.symm (v • e x)))
        rw [e.apply_symm_apply, mul_smul] }
  have hf : Function.Injective f := by
    intro u v h
    apply Units.ext
    have hh := DFunLike.congr_fun h (e.symm 1)
    change e.symm (u • e (e.symm 1)) = e.symm (v • e (e.symm 1)) at hh
    rw [e.apply_symm_apply] at hh
    simpa [Units.smul_def] using e.symm.injective hh
  let : Finite A := Finite.of_injective (fun a : A => (a : V → V)) DFunLike.coe_injective
  let P : Sylow q Kˣ := Classical.choice inferInstance
  let H := (P : Subgroup Kˣ).map f
  let eP := (P : Subgroup Kˣ).equivMapOfInjective f hf
  let : IsCyclic (P : Subgroup Kˣ) := inferInstance
  let : IsCyclic H := eP.isCyclic.mp inferInstance
  have hH : Nat.card H = q ^ (Nat.card A).factorization q := by
    rw [← Nat.card_congr eP.toEquiv, P.card_eq_multiplicity, Nat.card_units,
      show Nat.card K = p ^ m from GaloisField.card p m hm, factorization_card_linearAut_at_exact_degree hc hd]
  let S := Sylow.ofCard H hH
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  obtain ⟨T, hT⟩ := (hG.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq A T S
  let t : ρ.range →* H :=
    ((MulAut.conj g).toMonoidHom.comp ρ.range.subtype).codRestrict H (fun x => by
      have hx : (MulAut.conj g) x.val ∈ ((g • T : Sylow q A) : Subgroup A) := by
        rw [Sylow.coe_subgroup_smul]
        exact Subgroup.smul_mem_pointwise_smul_iff.mpr (hT x.property)
      rw [hg] at hx
      exact hx)
  exact isCyclic_of_injective t (fun _ _ h =>
    Subtype.val_injective ((MulAut.conj g).injective (congrArg Subtype.val h)))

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

/-- A stable space with no nonzero fixed vector has dimension divisible
by the multiplicative order of the coefficient prime. -/
theorem order_dvd_finrank_of_no_fixed {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Finite V] {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (ρ : G →* V ≃ₗ[ZMod p] V) (U : Submodule (ZMod p) V)
    (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U)
    (hzero : ∀ v ∈ U, (∀ g, ρ g v = v) → v = 0) :
    orderOf (p : ZMod q) ∣ Module.finrank (ZMod p) U := by
  let : MulAction G U :=
    { smul := fun g v => ⟨ρ g v.val, hU g v.val v.property⟩
      one_smul := fun v => Subtype.ext (by change ρ 1 v.val = v.val; rw [map_one]; rfl)
      mul_smul := fun g h v => Subtype.ext (by
        change ρ (g * h) v.val = ρ g (ρ h v.val)
        rw [map_mul, LinearEquiv.mul_apply]) }
  let A := MulAction.fixedPoints G U
  have hz (x : A) : x.val = 0 := by
    apply Subtype.ext
    exact hzero x.val.val x.val.property (fun g => congrArg Subtype.val (x.property g))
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

/-- The nonfixed summand of a prime-power action has dimension divisible
by the multiplicative order of the coefficient prime. -/
theorem order_dvd_finrank_averaging_kernel {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Finite V] {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0) :
    orderOf (p : ZMod q) ∣ Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker := by
  let U := (subgroup_average (⊤ : Subgroup G) ρ).ker
  apply order_dvd_finrank_of_no_fixed hG ρ U
  · intro g v hv
    change subgroup_average (⊤ : Subgroup G) ρ (ρ g v) = 0
    rw [← subgroup_average_commutes, show subgroup_average (⊤ : Subgroup G) ρ v = 0 from hv, map_zero]
  · intro v hv hfix
    have hh := subgroup_average_eq_self_of_fixed (⊤ : Subgroup G) ρ hr v (fun y => hfix y.val)
    exact hh.symm.trans hv
/-- A stable subspace of the moving summand has dimension divisible by
the first active dimension. -/
theorem order_dvd_finrank_le_averaging_kernel {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Finite V] {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (D : Submodule (ZMod p) V) (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D)
    (hDW : D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker) :
    orderOf (p : ZMod q) ∣ Module.finrank (ZMod p) D := by
  apply order_dvd_finrank_of_no_fixed hG ρ D hD
  intro v hv hfix
  have hh := subgroup_average_eq_self_of_fixed (⊤ : Subgroup G) ρ hr v (fun y => hfix y.val)
  exact hh.symm.trans (hDW hv)

/-- Two distinct invariant subspaces of the first active dimension
within the moving summand intersect trivially. -/
theorem disjoint_of_ne_invariant_finrank_order_le_averaging_kernel {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    {D E : Submodule (ZMod p) V}
    (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) (hE : ∀ g, ∀ v ∈ E, ρ g v ∈ E)
    (hDW : D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker)
    (hd : Module.finrank (ZMod p) D = orderOf (p : ZMod q))
    (he : Module.finrank (ZMod p) E = orderOf (p : ZMod q)) (hne : D ≠ E) :
    Disjoint D E := by
  rw [disjoint_iff]
  by_contra h
  have hpos : 0 < Module.finrank (ZMod p) ↥(D ⊓ E) :=
    Nat.pos_of_ne_zero (fun hh => h (Submodule.finrank_eq_zero.mp hh))
  have hs : ∀ g, ∀ v ∈ D ⊓ E, ρ g v ∈ D ⊓ E :=
    fun g v hv => ⟨hD g v hv.1, hE g v hv.2⟩
  have hm := Nat.le_of_dvd hpos
    (order_dvd_finrank_le_averaging_kernel hG ρ hr (D ⊓ E) hs (inf_le_left.trans hDW))
  have h₁ := Submodule.eq_of_le_of_finrank_le (inf_le_left : D ⊓ E ≤ D) (hd.symm ▸ hm)
  have h₂ := Submodule.eq_of_le_of_finrank_le (inf_le_right : D ⊓ E ≤ E) (he.symm ▸ hm)
  exact hne (h₁.symm.trans h₂)

set_option maxHeartbeats 1300000 in
/-- Pairwise disjoint subspaces of equal rank pack their nonzero vectors
into the nonzero vectors of the ambient subspace. -/
theorem card_mul_sub_one_le_of_disjoint_submodules {V I : Type*}
    [AddCommGroup V] [Finite V] [Finite I]
    {p m : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (W : Submodule (ZMod p) V) (D : I → Submodule (ZMod p) V)
    (hW : ∀ i, D i ≤ W) (hD : ∀ i, Module.finrank (ZMod p) (D i) = m)
    (hdj : ∀ i j, i ≠ j → Disjoint (D i) (D j)) :
    Nat.card I * (p ^ m - 1) ≤ p ^ Module.finrank (ZMod p) W - 1 := by
  classical
  let F := ZMod p
  let X (x : I) := {v : D x // v ≠ 0}
  let T := {v : W // v ≠ 0}
  have hcards (U : Submodule F V) :
      Nat.card {v : U // v ≠ 0} + 1 = p ^ Module.finrank F U := by
    let : Fintype U := Fintype.ofFinite _
    rw [← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe (0 : U)),
      Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
  let f (z : Σ D : I, X D) : T :=
    ⟨⟨z.2.val.val, hW z.1 z.2.val.property⟩,
      fun h => z.2.property (Subtype.ext (congrArg (fun x : W => x.val) h))⟩
  have hf : Function.Injective f := by
    intro x y heq
    have hv := congrArg (fun v : T => v.val.val) heq
    have hd : x.1 = y.1 := by
      by_contra hn
      have hd := hdj x.1 y.1 hn
      have hz := Submodule.disjoint_def.mp hd x.2.val.val x.2.val.property (hv.symm ▸ y.2.val.property)
      exact x.2.property (Subtype.ext hz)
    cases x with
    | mk x vx =>
      cases y with
      | mk y vy =>
        change x = y at hd
        subst y
        exact congrArg (Sigma.mk x) (Subtype.ext (Subtype.ext hv))
  let : Fintype I := Fintype.ofFinite _
  have hx (x : I) : Nat.card (X x) = p ^ m - 1 := by
    have hh := hcards (D x)
    rw [hD x] at hh
    change Nat.card (X x) + 1 = p ^ m at hh
    omega
  have hT : Nat.card T = p ^ Module.finrank F W - 1 := by
    have hh := hcards W
    change Nat.card T + 1 = p ^ Module.finrank F W at hh
    omega
  have hh := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma, hT] at hh
  simp only [hx, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at hh
  exact hh

set_option maxHeartbeats 1300000 in
/-- In a two-block moving summand, the invariant single-block
subspaces number at most one more than the field power of a block. -/
theorem card_invariant_finrank_order_le_two_block_averaging_kernel {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (hm : 0 < orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker =
      2 * orderOf (p : ZMod q)) :
    let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
    Nat.card {D : Submodule (ZMod p) V //
      D ≤ W ∧ Module.finrank (ZMod p) D = orderOf (p : ZMod q) ∧
        ∀ g, ∀ v ∈ D, ρ g v ∈ D} ≤ p ^ orderOf (p : ZMod q) + 1 := by
  classical
  let F := ZMod p
  let m := orderOf (p : ZMod q)
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  let I := {D : Submodule F V // D ≤ W ∧ Module.finrank F D = m ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  have hh := card_mul_sub_one_le_of_disjoint_submodules W (fun x : I => x.val)
    (fun x => x.property.1) (fun x => x.property.2.1) (fun x y h =>
      disjoint_of_ne_invariant_finrank_order_le_averaging_kernel hG ρ hr
        x.property.2.2 y.property.2.2 x.property.1 x.property.2.1 y.property.2.1
        (fun hxy => h (Subtype.ext hxy)))
  change Module.finrank F W = 2 * m at hw
  rw [hw] at hh
  have hp := (Fact.out : p.Prime).one_lt
  have hpos : 0 < p ^ m - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp hm.ne')
  have he : p ^ (2 * m) - 1 = (p ^ m + 1) * (p ^ m - 1) := by
    rw [two_mul, pow_add, Nat.mul_sub_left_distrib, mul_one, Nat.add_mul, one_mul]
    omega
  rw [he] at hh
  exact Nat.le_of_mul_le_mul_right hh hpos

open Classical in
set_option maxHeartbeats 1300000 in
/-- The weighted sum over invariant subspaces of two moving blocks
counts the zero and whole subspaces and bounds the intermediate ones
by their disjoint nonzero vectors. -/
theorem sum_two_block_weights_le_of_middle_count {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (hm : 0 < orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker =
      2 * orderOf (p : ZMod q))
    (c₀ n : ℕ) [Fintype {D : Submodule (ZMod p) V //
      D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}]
    (hn : Nat.card {D : Submodule (ZMod p) V //
      D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧
        Module.finrank (ZMod p) D = orderOf (p : ZMod q) ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D} ≤ n) :
    let m := orderOf (p : ZMod q)
    ∑ D : {D : Submodule (ZMod p) V //
      D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D},
      (if D.val = ⊥ then c₀ else p ^ (2 * m - Module.finrank (ZMod p) D.val)) ≤
      c₀ + 1 + n * p ^ m := by
  classical
  let F := ZMod p
  let m := orderOf (p : ZMod q)
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  let I := {D : Submodule F V // D ≤ W ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  let J := {D : Submodule F V // D ≤ W ∧ Module.finrank F D = m ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  let : Fintype J := Fintype.ofFinite _
  have hclasses (D : I) (hn : Module.finrank F D.val ≠ m) : D.val = ⊥ ∨ D.val = W := by
    obtain ⟨k, hk⟩ := order_dvd_finrank_le_averaging_kernel hG ρ hr D.val D.property.2 D.property.1
    have hle := Submodule.finrank_mono D.property.1
    change Module.finrank F D.val = m * k at hk
    change Module.finrank F D.val ≤ Module.finrank F W at hle
    change Module.finrank F W = 2 * m at hw
    have hk₂ : k ≤ 2 := by
      by_contra! h
      have hh := Nat.mul_lt_mul_of_pos_left h hm
      rw [← hk, Nat.mul_comm m 2, ← hw] at hh
      exact (not_lt_of_ge hle) hh
    have hk₁ : k ≠ 1 := fun h => hn (by rw [hk, h, mul_one])
    have hh : k = 0 ∨ k = 2 := by omega
    rcases hh with h | h
    · exact Or.inl (Submodule.finrank_eq_zero.mp (by rw [hk, h, mul_zero]))
    · exact Or.inr (Submodule.eq_of_le_of_finrank_le D.property.1 (by rw [hk, h, hw, Nat.mul_comm]))
  let f (D : I) : Bool ⊕ J :=
    if h : Module.finrank F D.val = m then Sum.inr ⟨D.val, D.property.1, h, D.property.2⟩
    else Sum.inl (decide (D.val = ⊥))
  have hf : Function.Injective f := by
    intro D E he
    change (if h : Module.finrank F D.val = m then _ else _) =
      (if h : Module.finrank F E.val = m then _ else _) at he
    by_cases hD : Module.finrank F D.val = m <;> by_cases hE : Module.finrank F E.val = m
    · simp only [dif_pos hD, dif_pos hE, Sum.inr.injEq] at he
      exact Subtype.ext (congrArg (fun z : J => z.val) he)
    · simp [hD, hE] at he
    · simp [hD, hE] at he
    · simp only [dif_neg hD, dif_neg hE, Sum.inl.injEq] at he
      have hiff : D.val = ⊥ ↔ E.val = ⊥ := by
        rwa [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq] at he
      apply Subtype.ext
      rcases hclasses D hD with h | h
      · exact h.trans (hiff.mp h).symm
      · rcases hclasses E hE with h' | h'
        · exact (hiff.mpr h').trans h'.symm
        · exact h.trans h'.symm
  let w : Bool ⊕ J → ℕ := Sum.elim (fun a => if a then c₀ else 1) (fun _ => p ^ m)
  have he (D : I) :
      (if D.val = ⊥ then c₀ else p ^ (2 * m - Module.finrank F D.val)) = w (f D) := by
    by_cases h : Module.finrank F D.val = m
    ·
      have hb : D.val ≠ ⊥ := by
        intro he
        have hh := congrArg (fun U : Submodule F V => Module.finrank F U) he
        rw [finrank_bot] at hh
        exact hm.ne' (h.symm.trans hh)
      simp only [f, dif_pos h, w, Sum.elim_inr, h, two_mul, Nat.add_sub_cancel, if_neg hb]
    · rcases hclasses D h with hv | hv
      · simp only [f, dif_neg h, w, Sum.elim_inl, hv, decide_true, if_true]
      · have hb : D.val ≠ ⊥ := by
          intro h
          have hh := congrArg (fun U : Submodule F V => Module.finrank F U) (hv.symm.trans h)
          rw [hw, finrank_bot] at hh
          omega
        have hh : Module.finrank F D.val = 2 * m :=
          (congrArg (fun U : Submodule F V => Module.finrank F U) hv).trans hw
        simp only [f, dif_neg h, w, Sum.elim_inl, hh, Nat.sub_self, pow_zero, decide_eq_true_eq, if_neg hb]
  change (∑ D : I, if D.val = ⊥ then c₀ else p ^ (2 * m - Module.finrank F D.val)) ≤ _
  calc
    _ = ∑ D : I, w (f D) := Finset.sum_congr rfl fun D _ => he D
    _ = ∑ z ∈ Finset.univ.image f, w z := (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ z, w z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = c₀ + 1 + Nat.card J * p ^ m := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp [w, Nat.card_eq_fintype_card, Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _
      hn) _

theorem sum_two_block_weights_le_of_zero_bound {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (hm : 0 < orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker =
      2 * orderOf (p : ZMod q))
    (c₀ : ℕ) [Fintype {D : Submodule (ZMod p) V //
      D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}] :
    let m := orderOf (p : ZMod q)
    ∑ D : {D : Submodule (ZMod p) V //
      D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D},
      (if D.val = ⊥ then c₀ else p ^ (2 * m - Module.finrank (ZMod p) D.val)) ≤
      c₀ + 1 + (p ^ m + 1) * p ^ m :=
  sum_two_block_weights_le_of_middle_count hG ρ hr hm hw c₀ _
    (card_invariant_finrank_order_le_two_block_averaging_kernel hG ρ hr hm hw)

theorem sum_pow_codim_invariant_submodules_le_two_block_averaging_kernel {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (hm : 0 < orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker =
      2 * orderOf (p : ZMod q))
    [Fintype {D : Submodule (ZMod p) V //
      D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}] :
    let m := orderOf (p : ZMod q)
    ∑ D : {D : Submodule (ZMod p) V //
      D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D},
      p ^ (2 * m - Module.finrank (ZMod p) D.val) ≤
      p ^ (2 * m) + 1 + (p ^ m + 1) * p ^ m := by
  classical
  refine (Finset.sum_le_sum (fun D _ => ?_)).trans
    (sum_two_block_weights_le_of_zero_bound hG ρ hr hm hw (p ^ (2 * orderOf (p : ZMod q))))
  split
  · rename_i h
    rw [h, finrank_bot, Nat.sub_zero]
  · rfl

/-- A moving summand below twice the first active dimension has no
proper nonzero invariant subspace. -/
theorem invariant_submodule_le_small_averaging_kernel_eq_bot_or_eq {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Finite V] {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker <
      2 * orderOf (p : ZMod q))
    (D : Submodule (ZMod p) V) (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D)
    (hDW : D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker) :
    D = ⊥ ∨ D = (subgroup_average (⊤ : Subgroup G) ρ).ker := by
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  let m := orderOf (p : ZMod q)
  by_cases hn : D = ⊥
  · exact Or.inl hn
  · right
    have hdpos : 0 < Module.finrank (ZMod p) D := by
      exact Nat.pos_of_ne_zero (fun he => hn (Submodule.finrank_eq_zero.mp he))
    have hdiv := order_dvd_finrank_le_averaging_kernel hG ρ hr D hD hDW
    have hl := Nat.le_of_dvd hdpos hdiv
    obtain ⟨k, hk⟩ := order_dvd_finrank_averaging_kernel hG ρ hr
    change Module.finrank (ZMod p) W = m * k at hk
    have hk' : k ≤ 1 := by
      by_contra he
      have h := Nat.mul_le_mul_left m (show 2 ≤ k by omega)
      rw [← hk, Nat.mul_comm m 2] at h
      exact (not_le_of_gt hw) h
    apply Submodule.eq_of_le_of_finrank_le hDW
    have hh := Nat.mul_le_mul_left m hk'
    rw [← hk, mul_one] at hh
    exact hh.trans hl

theorem invariant_submodule_le_averaging_kernel_eq_bot_or_eq {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Finite V] {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (hd : Module.finrank (ZMod p) V < 2 * orderOf (p : ZMod q))
    (D : Submodule (ZMod p) V) (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D)
    (hDW : D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker) :
    D = ⊥ ∨ D = (subgroup_average (⊤ : Subgroup G) ρ).ker :=
  invariant_submodule_le_small_averaging_kernel_eq_bot_or_eq hG ρ hr
    ((Submodule.finrank_le _).trans_lt hd) D hD hDW

set_option maxHeartbeats 1300000 in
open Classical in
/-- The larger multiplicity occurs precisely when the bottom acts
trivially and the full projected action is nontrivial. -/
theorem relative_fixed_quotient_card_eq_if_of_lt_two_order {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (hd : Module.finrank (ZMod p) V < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1) :
    let A := linear_fixed_submodule Y ρ
    let U := (linear_fixed_submodule ⊤ ρ).comap A.subtype
    Nat.card (A ⧸ U) =
      (if Y.map ρ = ⊥ ∧ ρ ≠ 1 then p ^ orderOf (p : ZMod q) else 1) := by
  classical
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
    have hm : 0 < m := by
      change Module.finrank (ZMod p) V < 2 * m at hd
      omega
    change Nat.card (A ⧸ U) = (if Y.map ρ = ⊥ ∧ ρ ≠ 1 then p ^ m else 1)
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, he, hb]
    rcases hb01 with h | h
    · have hρ : ρ = 1 := by
        have hW : Module.finrank F W = 0 := by
          change Module.finrank (ZMod p) W = 0
          rw [hb, h, mul_zero]
        have hB : B = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          dsimp [F] at hV hW ⊢
          omega
        ext g v
        have hv : v ∈ B := hB.symm ▸ Submodule.mem_top
        exact hv g (Subgroup.mem_top g)
      rw [h, mul_zero, pow_zero, if_neg (fun hh => hh.2 hρ)]
    · have hρ : ρ ≠ 1 := by
        intro heq
        have hB : B = ⊤ := by
          change linear_fixed_submodule ⊤ ρ = ⊤
          rw [heq]
          exact top_unique fun _ _ _ _ => rfl
        have hB' : Module.finrank F B = Module.finrank F V := by rw [hB, finrank_top]
        have hW : Module.finrank F W = 0 := by omega
        change Module.finrank F W = m * b at hb
        rw [h, mul_one] at hb
        exact (Nat.ne_of_gt hm) (hb.symm.trans hW)
      rw [h, mul_one, if_pos ⟨htriv, hρ⟩]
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
    change Nat.card (A ⧸ U) = (if Y.map ρ = ⊥ ∧ ρ ≠ 1 then p ^ m else 1)
    have hfalse : ¬ (Y.map ρ = ⊥ ∧ ρ ≠ 1) := fun h =>
      h.2 (MonoidHom.range_eq_bot_iff.mp (hfull.symm.trans h.1))
    rw [ht, Nat.card_unique, if_neg hfalse]

/-- The two possible relative fixed-space orders in the first active
degree range. -/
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
  classical
  dsimp only
  rw [relative_fixed_quotient_card_eq_if_of_lt_two_order hG hc Y ρ hr hd hval]
  split <;> simp only [true_or, or_true]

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

/-- With one moving block, each invariant subspace consists of a fixed
subspace and either zero or the whole moving summand. -/
theorem invariant_submodule_eq_fixed_or_sup_moving_of_small_kernel {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker <
      2 * orderOf (p : ZMod q))
    (D : Submodule (ZMod p) V) (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    let A := linear_fixed_submodule ⊤ ρ
    let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
    D = D ⊓ A ∨ D = (D ⊓ A) ⊔ W := by
  let A := linear_fixed_submodule ⊤ ρ
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  have hs := (invariant_submodule_eq_fixed_sup_moving (⊤ : Subgroup G) ρ hr D
    (fun g _ => hD g)).1
  change D = (D ⊓ (subgroup_average (⊤ : Subgroup G) ρ).range) ⊔ (D ⊓ W) at hs
  rw [subgroup_average_range ⊤ ρ hr] at hs
  have hDW (g : G) (v : V) (hv : v ∈ D ⊓ W) : ρ g v ∈ D ⊓ W := by
    refine ⟨hD g v hv.1, ?_⟩
    change subgroup_average (⊤ : Subgroup G) ρ (ρ g v) = 0
    rw [← subgroup_average_commutes, show subgroup_average (⊤ : Subgroup G) ρ v = 0 from hv.2, map_zero]
  rcases invariant_submodule_le_small_averaging_kernel_eq_bot_or_eq hG ρ hr hw (D ⊓ W) hDW inf_le_right with h | h
  · rw [h, sup_bot_eq] at hs
    exact Or.inl hs
  · rw [h] at hs
    exact Or.inr hs

theorem invariant_submodule_eq_fixed_or_sup_moving_of_lt_two_order {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (hd : Module.finrank (ZMod p) V < 2 * orderOf (p : ZMod q))
    (D : Submodule (ZMod p) V) (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    let A := linear_fixed_submodule ⊤ ρ
    let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
    D = D ⊓ A ∨ D = (D ⊓ A) ⊔ W :=
  invariant_submodule_eq_fixed_or_sup_moving_of_small_kernel hG ρ hr
    ((Submodule.finrank_le _).trans_lt hd) D hD

set_option maxHeartbeats 1300000 in
/-- At a prescribed projection, first factor the invariant span of
the bottom intersection. Every remaining kernel intersection then
contains either none or all of the nonfixed summand. -/
theorem saturated_kernel_intersection_fixed_or_sup_moving {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (z : SplitIntervalCoordinates Y ρ L) [Fintype (⊤ : Subgroup z.val.1)] :
    let J := z.val.1
    let σ := ρ.comp J.subtype
    let M := invariantSpan σ L
    let τ := quotientModuleAction σ M (invariantSpan_invariant σ L)
    let A := linear_fixed_submodule ⊤ τ
    let W := (subgroup_average (⊤ : Subgroup J) τ).ker
    let D' := z.val.2.map M.mkQ
    D' = D' ⊓ A ∨ D' = (D' ⊓ A) ⊔ W := by
  let J := z.val.1
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let hM := invariantSpan_invariant σ L
  let τ := quotientModuleAction σ M hM
  let D := z.val.2
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  have hdeg := (finrank_quotient_le_of_le (le_invariantSpan σ L)).trans_lt hd
  have hdet := invariant_map_mkQ σ M D hM (fun j => z.property.2.2 j.val j.property)
  exact invariant_submodule_eq_fixed_or_sup_moving_of_lt_two_order (hG.to_subgroup J) τ
    (pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc ⊤) hdeg (D.map M.mkQ) hdet

/-- Increasing the projected subgroup can only enlarge the invariant
span of a fixed bottom intersection. -/
theorem invariantSpan_restrict_mono {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (ρ : G →* V ≃ₗ[F] V)
    (L : Submodule F V) {J K : Subgroup G} (hJK : J ≤ K) :
    invariantSpan (ρ.comp J.subtype) L ≤ invariantSpan (ρ.comp K.subtype) L :=
  invariantSpan_le _ (le_invariantSpan _ L) (fun j =>
    invariantSpan_invariant (ρ.comp K.subtype) L ⟨j.val, hJK j.property⟩)

set_option maxHeartbeats 1300000 in
/-- If a projected action becomes trivial after enlarging the
projection and saturating the bottom, at least one full nonfixed
block has entered the saturated bottom. -/
theorem order_le_finrank_saturation_of_action_becomes_trivial {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) {J K : Subgroup G} (hJK : J ≤ K)
    (hact :
      let σ := ρ.comp J.subtype
      quotientModuleAction σ (invariantSpan σ L) (invariantSpan_invariant σ L) ≠ 1)
    (htriv :
      let σ := ρ.comp K.subtype
      quotientModuleAction σ (invariantSpan σ L) (invariantSpan_invariant σ L) = 1) :
    orderOf (p : ZMod q) ≤
      Module.finrank (ZMod p) ((invariantSpan (ρ.comp K.subtype) L).map L.mkQ) := by
  let F := ZMod p
  let σ := ρ.comp J.subtype
  let σ' := ρ.comp K.subtype
  let M := invariantSpan σ L
  let N := invariantSpan σ' L
  let τ := quotientModuleAction σ M (invariantSpan_invariant σ L)
  let τ' := quotientModuleAction σ' N (invariantSpan_invariant σ' L)
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let U := (subgroup_average (⊤ : Subgroup J) τ).ker
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hU : U ≠ ⊥ := by
    intro he
    have hinj : Function.Injective (subgroup_average (⊤ : Subgroup J) τ) :=
      LinearMap.ker_eq_bot.mp he
    have hf (v : V ⧸ M) : subgroup_average (⊤ : Subgroup J) τ v = v :=
      hinj (subgroup_average_eq_self_of_fixed _ τ hr _ (subgroup_average_fixed _ τ v))
    apply hact
    apply MonoidHom.ext
    intro j
    apply LinearEquiv.ext
    intro v
    have he := subgroup_average_fixed (⊤ : Subgroup J) τ v ⟨j, Subgroup.mem_top j⟩
    rw [hf] at he
    exact he
  have hpos : 0 < Module.finrank F U :=
    Nat.pos_of_ne_zero (fun he => hU (Submodule.finrank_eq_zero.mp he))
  have hdiv := order_dvd_finrank_averaging_kernel (hG.to_subgroup J) τ hr
  have hMN : M ≤ N := invariantSpan_restrict_mono ρ L hJK
  let f : (V ⧸ M) →ₗ[F] (V ⧸ N) := M.mapQ N LinearMap.id hMN
  have hmap (j : J) (v : V ⧸ M) : f (τ j v) = f v := by
    obtain ⟨v, rfl⟩ := M.mkQ_surjective v
    change τ' ⟨j.val, hJK j.property⟩ (N.mkQ v) = N.mkQ v
    have ht : τ' = 1 := htriv
    rw [ht]
    rfl
  have hker : f.ker = N.map M.mkQ := by
    change (M.mapQ N LinearMap.id hMN).ker = N.map M.mkQ
    rw [Submodule.ker_mapQ, Submodule.comap_id]
  have hle : U ≤ N.map M.mkQ := by
    rw [← hker]
    intro v hv
    have he : f (subgroup_average (⊤ : Subgroup J) τ v) = f v := by
      rw [subgroup_average_apply, map_smul, map_sum]
      simp only [hmap, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F,
        smul_smul, inv_mul_cancel₀ hr, one_smul]
    change subgroup_average (⊤ : Subgroup J) τ v = 0 at hv
    rw [hv, map_zero] at he
    exact LinearMap.mem_ker.mpr he.symm
  have hl := le_invariantSpan σ L
  have hml := Submodule.finrank_mono hl
  have hn := finrank_map_mkQ_add M N hMN
  have hn' := finrank_map_mkQ_add L N (hl.trans hMN)
  have hsum : Module.finrank F (N.map M.mkQ) + Module.finrank F L ≤
      Module.finrank F (N.map L.mkQ) + Module.finrank F L := by
    calc
      _ ≤ Module.finrank F (N.map M.mkQ) + Module.finrank F M :=
        Nat.add_le_add_left hml _
      _ = Module.finrank F N := hn
      _ = _ := hn'.symm
  have hq := Nat.le_of_add_le_add_right hsum
  exact ((Nat.le_of_dvd hpos hdiv).trans (Submodule.finrank_mono hle)).trans hq

/-- A cyclic prime-power subgroup chain embeds into an elementary
coordinate flag. Evaluation at the chosen coordinate becomes
surjective exactly above its prescribed order threshold. -/
theorem exists_elementary_projection_flag_at_coordinate {q a : ℕ} [Fact q.Prime]
    {Q : Type*} [CommGroup Q] [Finite Q] [IsCyclic Q] (hQ : Nat.card Q = q ^ a)
    (j : Fin a) :
    ∃ η : Subgroup Q ↪ Subgroup (Multiplicative (Fin a → ZMod q)),
      (∀ U, Nat.card (η U) = Nat.card U) ∧
        ∀ U, ((elementary_coordinate (p := q) j).comp (η U).subtype).range =
          if q ^ j.val < Nat.card U then ⊤ else ⊥ := by
  classical
  have hq : q.Prime := Fact.out
  have hd (U : Subgroup Q) : ∃ k ≤ a, Nat.card U = q ^ k :=
    (Nat.dvd_prime_pow hq).mp (hQ ▸ Subgroup.card_subgroup_dvd_card U)
  choose k hk hc using hd
  let V := Multiplicative (Fin a → ZMod q)
  let F (U : Subgroup Q) : Subgroup V := (elementary_initial_coordinates (p := q) (hk U)).range
  have hF (U : Subgroup Q) : Nat.card (F U) = Nat.card U := by
    have h := Nat.card_congr (MonoidHom.ofInjective
      (elementary_initial_coordinates_injective (p := q) (hk U))).toEquiv
    change Nat.card (Multiplicative (Fin (k U) → ZMod q)) = Nat.card (F U) at h
    rw [← h, hc U]
    change Nat.card (Fin (k U) → ZMod q) = q ^ k U
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have hFi : Function.Injective F := by
    intro U W he
    exact cyclic_subgroup_card_injective ((hF U).symm.trans
      ((congrArg (fun T : Subgroup V => Nat.card T) he).trans (hF W)))
  refine ⟨⟨F, hFi⟩, hF, fun U => ?_⟩
  change ((elementary_coordinate (p := q) j).comp (F U).subtype).range =
    if q ^ j.val < Nat.card U then ⊤ else ⊥
  rw [hc U]
  by_cases hh : j.val < k U
  · rw [if_pos ((pow_lt_pow_iff_right₀ hq.one_lt).mpr hh)]
    apply MonoidHom.range_eq_top.mpr
    intro x
    refine ⟨⟨elementary_initial_coordinates (hk U) (Multiplicative.ofAdd fun _ => Multiplicative.toAdd x),
      ⟨_, rfl⟩⟩, ?_⟩
    change Multiplicative.ofAdd (if hj : j.val < k U then Multiplicative.toAdd x else 0) = x
    rw [dif_pos hh]
    rfl
  · rw [if_neg (fun ht => hh ((pow_lt_pow_iff_right₀ hq.one_lt).mp ht))]
    apply MonoidHom.range_eq_bot_iff.mpr
    apply MonoidHom.ext
    rintro ⟨x, ⟨y, rfl⟩⟩
    change Multiplicative.ofAdd (if hj : j.val < k U then (Multiplicative.toAdd y) ⟨j.val, hj⟩ else 0) = 1
    rw [dif_neg hh]
    rfl

/-- The coefficient action after saturating the bottom intersection
under a prescribed projected subgroup. -/
noncomputable def saturatedProjectionAction {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V] (ρ : G →* V ≃ₗ[F] V)
    (L : Submodule F V) (J : Subgroup G) :
    J →* (V ⧸ invariantSpan (ρ.comp J.subtype) L) ≃ₗ[F] (V ⧸ invariantSpan (ρ.comp J.subtype) L) :=
  quotientModuleAction (ρ.comp J.subtype) _ (invariantSpan_invariant (ρ.comp J.subtype) L)

set_option maxHeartbeats 1300000 in
/-- In a chain of projections the first nontrivial saturated action
gives a coordinate cut. Beyond it, each trivial saturated action has
already absorbed at least one full nonfixed block. -/
theorem exists_saturated_projection_cut {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G) (hi : Y.index = q ^ a)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hchain : ∀ J K : Subgroup G, Y ≤ J → Y ≤ K → J ≤ K ∨ K ≤ J)
    (hactive : ∃ J : Subgroup G, Y < J ∧ saturatedProjectionAction ρ L J ≠ 1) :
    ∃ j : Fin a, ∀ J : Subgroup G, Y ≤ J →
      (Y < J → saturatedProjectionAction ρ L J ≠ 1 → q ^ j.val < Y.relIndex J) ∧
      (q ^ j.val < Y.relIndex J → saturatedProjectionAction ρ L J = 1 →
        orderOf (p : ZMod q) ≤ Module.finrank (ZMod p) ((invariantSpan (ρ.comp J.subtype) L).map L.mkQ)) := by
  classical
  have hq : q.Prime := Fact.out
  have hrank (J : Subgroup G) (hJ : Y ≤ J) : ∃ r ≤ a, Y.relIndex J = q ^ r :=
    (Nat.dvd_prime_pow hq).mp (hi ▸ Subgroup.relIndex_dvd_index_of_le hJ)
  have ex (J : Subgroup G) (hJ : Y < J) (ha : saturatedProjectionAction ρ L J ≠ 1) :
      ∃ s, Y < J ∧ saturatedProjectionAction ρ L J ≠ 1 ∧ s < a ∧ Y.relIndex J = q ^ (s + 1) := by
    obtain ⟨r, hr, hJr⟩ := hrank J hJ.le
    have hr0 : r ≠ 0 := by
      intro he
      rw [he, pow_zero] at hJr
      exact hJ.not_ge (Subgroup.relIndex_eq_one.mp hJr)
    refine ⟨r - 1, hJ, ha, by omega, ?_⟩
    rw [show r - 1 + 1 = r by omega]
    exact hJr
  let P (s : ℕ) := ∃ J : Subgroup G,
    Y < J ∧ saturatedProjectionAction ρ L J ≠ 1 ∧ s < a ∧ Y.relIndex J = q ^ (s + 1)
  have hP : ∃ s, P s := by
    obtain ⟨J, hJ, ha⟩ := hactive
    obtain ⟨s, hs⟩ := ex J hJ ha
    exact ⟨s, J, hs⟩
  let s := Nat.find hP
  obtain ⟨U, hU, hUa, hs, hUr⟩ := Nat.find_spec hP
  refine ⟨⟨s, hs⟩, fun J hJ => ⟨?_, ?_⟩⟩
  · intro hYJ ha
    obtain ⟨r, hh⟩ := ex J hYJ ha
    have hsr : s ≤ r := Nat.find_min' hP (show P r from ⟨J, hh⟩)
    change q ^ s < Y.relIndex J
    rw [hh.2.2.2, pow_lt_pow_iff_right₀ hq.one_lt]
    omega
  · intro hgt ht
    obtain ⟨r, _, hJr⟩ := hrank J hJ
    change q ^ s < Y.relIndex J at hgt
    rw [hJr, pow_lt_pow_iff_right₀ hq.one_lt] at hgt
    have hle : Y.relIndex U ≤ Y.relIndex J := by
      rw [hUr, hJr]
      exact Nat.pow_le_pow_right hq.pos (by omega)
    have hUJ : U ≤ J := by
      rcases hchain U J hU.le hJ with h | h
      · exact h
      · have hm := Subgroup.relIndex_mul_relIndex Y J U hJ h
        have hpos : 0 < Y.relIndex J := hJr.symm ▸ pow_pos hq.pos _
        have hh : Y.relIndex J * J.relIndex U ≤ Y.relIndex J * 1 := by rw [hm, mul_one]; exact hle
        have hr : J.relIndex U ≤ 1 := Nat.le_of_mul_le_mul_left hh hpos
        have hu : J.relIndex U ≠ 0 :=
          fun he => (Nat.ne_of_gt (hUr.symm ▸ pow_pos hq.pos _)) (by rw [← hm, he, mul_zero])
        exact Subgroup.relIndex_eq_one.mp (by omega)
    exact order_le_finrank_saturation_of_action_becomes_trivial hG hc ρ L hUJ hUa ht

/-- Lift the moving block of a quotient through a linear section. Its
complement contains the whole kernel and the preimage of the fixed block. -/
theorem exists_isCompl_comap_and_map_eq {F U Q : Type*} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup Q] [Module F Q]
    (f : U →ₗ[F] Q) (hf : Function.Surjective f)
    (A W : Submodule F Q) (h : IsCompl A W) :
    ∃ B : Submodule F U, IsCompl (A.comap f) B ∧ B.map f = W ∧
      Disjoint B (LinearMap.ker f) := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hfs (w : Q) : f (s w) = w := by
    exact DFunLike.congr_fun hs w
  refine ⟨W.map s, ?_, ?_, ?_⟩
  · constructor
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx'
      have ha : w ∈ A := by simpa only [Submodule.mem_comap, hfs] using hx
      rw [(Submodule.disjoint_def.mp h.disjoint) w ha hw, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨a, ha, w, hw, haw⟩ := Submodule.mem_sup.mp
        (show f x ∈ A ⊔ W by rw [h.sup_eq_top]; trivial)
      apply Submodule.mem_sup.mpr
      refine ⟨x - s w, ?_, s w, Submodule.mem_map.mpr ⟨w, hw, rfl⟩, sub_add_cancel _ _⟩
      change f (x - s w) ∈ A
      rwa [map_sub, hfs, ← haw, add_sub_cancel_right]
  · rw [← Submodule.map_comp, hs, Submodule.map_id]
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨w, _, rfl⟩ := Submodule.mem_map.mp hx
    have hz : w = 0 := (hfs w).symm.trans (LinearMap.mem_ker.mp hx')
    rw [hz, map_zero]

/-- Match two decompositions with the same total and moving dimensions. -/
theorem exists_equiv_map_complementary_blocks {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {A W : Submodule F U} {A' W' : Submodule F V}
    (h : IsCompl A W) (h' : IsCompl A' W')
    (hd : Module.finrank F U = Module.finrank F V)
    (hw : Module.finrank F W = Module.finrank F W') :
    ∃ e : U ≃ₗ[F] V, A.map e.toLinearMap = A' ∧ W.map e.toLinearMap = W' := by
  have ha := Submodule.finrank_add_eq_of_isCompl h
  have ha' := Submodule.finrank_add_eq_of_isCompl h'
  let a : A ≃ₗ[F] A' := LinearEquiv.ofFinrankEq _ _ (by omega)
  let w : W ≃ₗ[F] W' := LinearEquiv.ofFinrankEq _ _ hw
  let e := (A.prodEquivOfIsCompl W h).symm.trans
    ((a.prodCongr w).trans (A'.prodEquivOfIsCompl W' h'))
  have hea (x : A) : e x.val = (a x).val := by
    simp [e, Submodule.coe_prodEquivOfIsCompl']
  have hew (x : W) : e x.val = (w x).val := by
    simp [e, Submodule.coe_prodEquivOfIsCompl']
  refine ⟨e, Submodule.ext fun x => ⟨?_, ?_⟩, Submodule.ext fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    change e y ∈ A'
    rw [hea ⟨y, hy⟩]
    exact (a ⟨y, hy⟩).property
  · intro hx
    obtain ⟨y, hy⟩ := a.surjective ⟨x, hx⟩
    exact Submodule.mem_map.mpr ⟨y.val, y.property, (hea y).trans (congrArg Subtype.val hy)⟩
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    change e y ∈ W'
    rw [hew ⟨y, hy⟩]
    exact (w ⟨y, hy⟩).property
  · intro hx
    obtain ⟨y, hy⟩ := w.surjective ⟨x, hx⟩
    exact Submodule.mem_map.mpr ⟨y.val, y.property, (hew y).trans (congrArg Subtype.val hy)⟩

/-- Transfer each kernel intersection to the model while preserving its
dimension and whether its saturated image contains the moving block. -/
theorem exists_equiv_transport_kernel_intersections {F U Q V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup Q] [Module F Q] [FiniteDimensional F Q]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (f : U →ₗ[F] Q) (hf : Function.Surjective f)
    {A W : Submodule F Q} {A' W' : Submodule F V}
    (h : IsCompl A W) (h' : IsCompl A' W')
    (hd : Module.finrank F U = Module.finrank F V)
    (hw : Module.finrank F W = Module.finrank F W') :
    ∃ e : U ≃ₗ[F] V, ∀ D : Submodule F U, LinearMap.ker f ≤ D →
      (D.map f ≤ A → D.map e.toLinearMap ≤ A') ∧
      (W ≤ D.map f ↔ W' ≤ D.map e.toLinearMap) := by
  obtain ⟨B, hB, hBW, hBk⟩ := exists_isCompl_comap_and_map_eq f hf A W h
  have hBf : Function.Injective (f.comp B.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    change x = 0
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp hBk) x.val x.property
      (LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx))
  have hr : LinearMap.range (f.comp B.subtype) = W := by
    rw [LinearMap.range_comp, Submodule.range_subtype, hBW]
  have hb : Module.finrank F B = Module.finrank F W' := by
    rw [← hw, ← hr]
    exact (LinearEquiv.ofInjective _ hBf).finrank_eq
  obtain ⟨e, heA, heW⟩ := exists_equiv_map_complementary_blocks hB h' hd hb
  refine ⟨e, fun D hD => ⟨?_, ?_⟩⟩
  · intro hDA
    rw [← heA]
    exact Submodule.map_mono (Submodule.map_le_iff_le_comap.mp hDA)
  · rw [← hBW, ← heW]
    have hpre : (D.map f).comap f = D := by
      rw [Submodule.comap_map_eq, sup_eq_left.mpr hD]
    constructor
    · intro hBD
      exact Submodule.map_mono (hpre ▸ Submodule.map_le_iff_le_comap.mp hBD)
    · intro hBD
      exact Submodule.map_mono ((Submodule.map_le_map_iff_of_injective e.injective B D).mp hBD)

/-- When saturation absorbs a full moving dimension, place the
model's whole moving block inside the image of the saturation. -/
theorem exists_equiv_transport_absorbed_block {F U V : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (M : Submodule F U) (W' : Submodule F V)
    (hd : Module.finrank F U = Module.finrank F V)
    (hw : Module.finrank F W' ≤ Module.finrank F M) :
    ∃ e : U ≃ₗ[F] V, W' ≤ M.map e.toLinearMap := by
  obtain ⟨i, hi⟩ := (finrank_le_iff_exists_linearMap (R := F) (M := W') (M' := M)).mp hw
  let f := M.subtype.comp i
  have hf : Function.Injective f := Subtype.val_injective.comp hi
  let B := LinearMap.range f
  have hBM : B ≤ M := by
    rintro x ⟨y, rfl⟩
    exact (i y).property
  have hb : Module.finrank F B = Module.finrank F W' :=
    (LinearEquiv.ofInjective f hf).finrank_eq.symm
  obtain ⟨A, hA⟩ := Submodule.exists_isCompl B
  obtain ⟨A', hA'⟩ := Submodule.exists_isCompl W'
  obtain ⟨e, _, he⟩ := exists_equiv_map_complementary_blocks hA.symm hA'.symm hd hb
  exact ⟨e, he ▸ Submodule.map_mono hBM⟩

/-- The nontrivial image of a prime-power action in the first active
degree range is faithfully parametrized by the additive group of the prime field. -/
theorem exists_prime_image_action_of_lt_two_order {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (ρ : G →* V ≃ₗ[ZMod p] V) (hρ : ρ ≠ 1) :
    ∃ ψ : Multiplicative (ZMod q) →* V ≃ₗ[ZMod p] V,
      Function.Injective ψ ∧ ψ.range = ρ.range := by
  have hcard : Nat.card ρ.range = q := by
    rcases pgroup_linear_action_card_eq_one_or_prime_of_lt_two_order hG hc hd hval ρ with h | h
    · exfalso
      apply hρ
      apply MonoidHom.ext
      intro g
      have hs := (Nat.card_eq_one_iff_unique.mp h).1
      exact congrArg Subtype.val (hs.elim (ρ.rangeRestrict g) 1)
    · exact h
  have hq : Nat.card (Multiplicative (ZMod q)) = q := by
    change Nat.card (ZMod q) = q
    simp [Nat.card_eq_fintype_card, ZMod.card]
  let e : Multiplicative (ZMod q) ≃* ρ.range := mulEquivOfPrimeCardEq hq hcard
  refine ⟨ρ.range.subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (e y).property
  · intro hx
    obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

/-- A nontrivial finite prime-power action supplies a faithful prime-order
action on the same module. -/
theorem exists_prime_subaction {G H : Type*} [Group G] [Finite G] [Group H]
    {q : ℕ} [Fact q.Prime] (hG : IsPGroup q G) (ρ : G →* H) (hρ : ρ ≠ 1) :
    ∃ ψ : Multiplicative (ZMod q) →* H, Function.Injective ψ := by
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  let : Nontrivial ρ.range := by
    by_contra! h
    apply hρ
    ext g
    exact congrArg Subtype.val (Subsingleton.elim (ρ.rangeRestrict g) 1)
  obtain ⟨N, _, hN⟩ :=
    exists_central_prime_layer (hG.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective)
  have hq : Nat.card (Multiplicative (ZMod q)) = q := by
    change Nat.card (ZMod q) = q
    simp [Nat.card_eq_fintype_card, ZMod.card]
  let e : Multiplicative (ZMod q) ≃* N := mulEquivOfPrimeCardEq hq hN
  exact ⟨ρ.range.subtype.comp (N.subtype.comp e.toMonoidHom),
    Subtype.val_injective.comp (Subtype.val_injective.comp e.injective)⟩

/-- Pull a prime-order image back along the cutoff coordinate of the elementary
projection flag. Each active projection has the full original image. -/
theorem exists_elementary_projection_flag_with_image {q a : ℕ} [Fact q.Prime]
    {Q H : Type*} [CommGroup Q] [Finite Q] [IsCyclic Q] [Group H]
    (hQ : Nat.card Q = q ^ a) (j : Fin a) (ψ : Multiplicative (ZMod q) →* H) :
    ∃ η : Subgroup Q ↪ Subgroup (Multiplicative (Fin a → ZMod q)),
      (∀ U, Nat.card (η U) = Nat.card U) ∧
        ∀ U, ((ψ.comp (elementary_coordinate (p := q) j)).comp (η U).subtype).range =
          if q ^ j.val < Nat.card U then ψ.range else ⊥ := by
  classical
  obtain ⟨η, hc, hη⟩ := exists_elementary_projection_flag_at_coordinate hQ j
  refine ⟨η, hc, fun U => ?_⟩
  rw [MonoidHom.comp_assoc, MonoidHom.range_comp, hη U]
  split
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, Subgroup.mem_top y, hy⟩⟩
  · exact Subgroup.map_bot ψ

/-- The fixed space of an action is determined by its image. -/
theorem linear_fixed_submodule_top_eq_of_range_eq {G H F V : Type*}
    [Group G] [Group H] [Field F] [AddCommGroup V] [Module F V]
    {ρ : G →* V ≃ₗ[F] V} {σ : H →* V ≃ₗ[F] V} (h : ρ.range = σ.range) :
    linear_fixed_submodule ⊤ ρ = linear_fixed_submodule ⊤ σ := by
  ext v
  constructor
  · intro hv g _
    have hg : σ g ∈ ρ.range := h.symm ▸ (show σ g ∈ σ.range from ⟨g, rfl⟩)
    obtain ⟨x, hx⟩ := hg
    rw [← hx]
    exact hv x (Subgroup.mem_top x)
  · intro hv g _
    have hg : ρ g ∈ σ.range := h ▸ (show ρ g ∈ ρ.range from ⟨g, rfl⟩)
    obtain ⟨x, hx⟩ := hg
    rw [← hx]
    exact hv x (Subgroup.mem_top x)

/-- A nontrivial action in this range has exactly one block's worth
of moving dimension. -/
theorem finrank_averaging_kernel_eq_order_of_lt_two_order {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (hd : Module.finrank (ZMod p) V < 2 * orderOf (p : ZMod q)) (hρ : ρ ≠ 1) :
    Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker =
      orderOf (p : ZMod q) := by
  let T := subgroup_average (⊤ : Subgroup G) ρ
  have hn : Module.finrank (ZMod p) T.ker ≠ 0 := by
    intro hz
    have hi := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
    have ht (v : V) : T v = v :=
      hi (subgroup_average_eq_self_of_fixed _ ρ hr _ (subgroup_average_fixed _ ρ v))
    apply hρ
    ext g v
    have hh := subgroup_average_fixed (⊤ : Subgroup G) ρ v ⟨g, Subgroup.mem_top g⟩
    change ρ g (T v) = T v at hh
    rwa [ht] at hh
  obtain ⟨k, hk⟩ := order_dvd_finrank_averaging_kernel hG ρ hr
  change Module.finrank (ZMod p) T.ker = _ at hk
  have hlt : Module.finrank (ZMod p) T.ker < 2 * orderOf (p : ZMod q) :=
    (Submodule.finrank_le _).trans_lt hd
  have hk0 : k ≠ 0 := fun he => hn (by rw [hk, he, mul_zero])
  have hk2 : k < 2 := by
    by_contra he
    have hl := Nat.mul_le_mul_left (orderOf (p : ZMod q)) (show 2 ≤ k by omega)
    rw [← hk, mul_comm _ 2] at hl
    exact (not_le_of_gt hlt) hl
  change Module.finrank (ZMod p) T.ker = _
  rw [hk, show k = 1 by omega, mul_one]

/-- The fixed and moving blocks of an invertible subgroup average are complementary. -/
theorem isCompl_fixed_averaging_kernel {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hr : (Fintype.card Y : F) ≠ 0) :
    IsCompl (linear_fixed_submodule Y ρ) (subgroup_average Y ρ).ker := by
  have h : IsIdempotentElem (subgroup_average Y ρ) := by
    apply LinearMap.ext
    intro v
    exact subgroup_average_eq_self_of_fixed Y ρ hr _ (subgroup_average_fixed Y ρ v)
  simpa only [subgroup_average_range Y ρ hr] using LinearMap.IsIdempotentElem.isCompl h

/-- Adding a trivial factor leaves the moving block unchanged and
adds the full factor to the fixed space. -/
theorem actionWithTrivialFactor_averaging_blocks {G F V P : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup P] [Module F P] (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[F] V) (hr : (Fintype.card Y : F) ≠ 0) :
    linear_fixed_submodule Y (actionWithTrivialFactor (P := P) ρ) =
      (linear_fixed_submodule Y ρ).prod ⊤ ∧
    (subgroup_average Y (actionWithTrivialFactor (P := P) ρ)).ker =
      (subgroup_average Y ρ).ker.prod ⊥ := by
  constructor
  · ext x
    constructor
    · intro hx
      exact ⟨fun g hg => congrArg Prod.fst (hx g hg), Submodule.mem_top⟩
    · intro hx g hg
      exact Prod.ext (hx.1 g hg) rfl
  · have hav (x : V × P) :
        subgroup_average Y (actionWithTrivialFactor ρ) x = (subgroup_average Y ρ x.1, x.2) := by
      rw [subgroup_average_apply, subgroup_average_apply]
      apply Prod.ext
      · simp only [actionWithTrivialFactor_apply, Prod.smul_fst, Prod.fst_sum]
      · simp only [actionWithTrivialFactor_apply, Prod.smul_snd, Prod.snd_sum, Finset.sum_const,
          Finset.card_univ, ← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hr, one_smul]
    ext x
    rw [LinearMap.mem_ker, hav]
    change (_, _) = (0, 0) ↔ _ = 0 ∧ _ = 0
    simp only [Prod.mk.injEq]

/-- A trivial padding space realizes any larger prescribed dimension. -/
theorem finrank_with_trivial_padding {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {d : ℕ} (hd : Module.finrank F V ≤ d) :
    Module.finrank F (V × (Fin (d - Module.finrank F V) → F)) = d := by
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- A quotient of an invertible linear action is trivial precisely
when its kernel contains the moving block. -/
theorem quotient_action_eq_one_iff_averaging_kernel_le {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V] [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[F] V) (hr : (Fintype.card (⊤ : Subgroup G) : F) ≠ 0)
    (D : Submodule F V) (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    quotientModuleAction ρ D hD = 1 ↔ (subgroup_average (⊤ : Subgroup G) ρ).ker ≤ D := by
  let T := subgroup_average (⊤ : Subgroup G) ρ
  let τ := quotientModuleAction ρ D hD
  have hq (g : G) (v : V) : D.mkQ (ρ g v) = τ g (D.mkQ v) := rfl
  change τ = 1 ↔ T.ker ≤ D
  constructor
  · intro hτ v hv
    have hmap (g : G) : D.mkQ (ρ g v) = D.mkQ v := by
      rw [hq, hτ]
      rfl
    have hv' : D.mkQ (T v) = D.mkQ v := by
      rw [show T v = _ from subgroup_average_apply ⊤ ρ v, map_smul, map_sum]
      simp only [hmap, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F,
        smul_smul, inv_mul_cancel₀ hr, one_smul]
    change T v = 0 at hv
    rw [hv, map_zero] at hv'
    rw [← Submodule.ker_mkQ D]
    exact LinearMap.mem_ker.mpr hv'.symm
  · intro hK
    ext g z
    obtain ⟨v, rfl⟩ := D.mkQ_surjective z
    change τ g (D.mkQ v) = D.mkQ v
    rw [← hq]
    apply sub_eq_zero.mp
    rw [← map_sub]
    suffices hm : ρ g v - v ∈ D by
      rw [← Submodule.ker_mkQ D] at hm
      exact LinearMap.mem_ker.mp hm
    apply hK
    change T (ρ g v - v) = 0
    rw [map_sub, ← subgroup_average_commutes]
    exact sub_eq_zero.mpr (subgroup_average_fixed ⊤ ρ v ⟨g, Subgroup.mem_top g⟩)

/-- For an intersection containing the saturated bottom, testing
triviality can be done entirely on the saturated quotient. -/
theorem quotient_action_eq_one_iff_saturated_moving_le {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V] [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[F] V) (hr : (Fintype.card (⊤ : Subgroup G) : F) ≠ 0)
    (M D : Submodule F V) (hMD : M ≤ D)
    (hM : ∀ g, ∀ v ∈ M, ρ g v ∈ M) (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    quotientModuleAction ρ D hD = 1 ↔
      (subgroup_average (⊤ : Subgroup G) (quotientModuleAction ρ M hM)).ker ≤ D.map M.mkQ := by
  let τ := quotientModuleAction ρ M hM
  let σ := quotientModuleAction τ (D.map M.mkQ) (invariant_map_mkQ ρ M D hM hD)
  let e := Submodule.quotientQuotientEquivQuotient M D hMD
  have he (g : G) (v : (V ⧸ M) ⧸ D.map M.mkQ) :
      e (σ g v) = quotientModuleAction ρ D hD g (e v) :=
    quotientQuotientEquiv_intertwines ρ M D hMD hM hD g v
  rw [← quotient_action_eq_one_iff_averaging_kernel_le τ hr (D.map M.mkQ)
    (invariant_map_mkQ ρ M D hM hD)]
  change quotientModuleAction ρ D hD = 1 ↔ σ = 1
  constructor
  · intro h
    ext g v
    apply e.injective
    rw [he, h]
    rfl
  · intro h
    ext g v
    obtain ⟨x, rfl⟩ := e.surjective v
    rw [← he, h]
    rfl

/-- A subspace in the fixed block or containing the moving block is invariant. -/
theorem invariant_of_le_fixed_or_averaging_kernel_le {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V] [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[F] V) (D : Submodule F V)
    (h : D ≤ linear_fixed_submodule ⊤ ρ ∨ (subgroup_average (⊤ : Subgroup G) ρ).ker ≤ D) :
    ∀ g, ∀ v ∈ D, ρ g v ∈ D := by
  intro g v hv
  rcases h with hf | hm
  · rw [hf hv g (Subgroup.mem_top g)]
    exact hv
  · have hd : ρ g v - v ∈ (subgroup_average (⊤ : Subgroup G) ρ).ker := by
      change subgroup_average (⊤ : Subgroup G) ρ (ρ g v - v) = 0
      rw [map_sub, ← subgroup_average_commutes]
      exact sub_eq_zero.mpr (subgroup_average_fixed ⊤ ρ v ⟨g, Subgroup.mem_top g⟩)
    simpa only [sub_add_cancel] using D.add_mem (hm hd) hv

/-- A nontrivial prime-power action in exactly one moving-block dimension
has no fixed vectors. -/
theorem linear_fixed_submodule_top_eq_bot_at_exact_degree {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (ρ : G →* V ≃ₗ[ZMod p] V)
    (hd : Module.finrank (ZMod p) V ≤ orderOf (p : ZMod q)) (hρ : ρ ≠ 1) :
    linear_fixed_submodule ⊤ ρ = ⊥ := by
  let : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro hz
    exact ((Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm)
      ((ZMod.natCast_eq_zero_iff p q).mp hz)
  have hm := (isUnit_iff_ne_zero.mpr hp0).isOfFinOrder.orderOf_pos
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc (⊤ : Subgroup G)
  have hw := finrank_averaging_kernel_eq_order_of_lt_two_order hG ρ hr (by omega) hρ
  have hf := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ ρ hr)
  rw [hw] at hf
  exact Submodule.finrank_eq_zero.mp (by omega)

open Classical in
/-- At most one moving block suffices to classify the relative fixed-space
order even when the action image contains higher prime powers. -/
theorem relative_fixed_quotient_card_eq_if_of_le_order {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (hd : Module.finrank (ZMod p) V ≤ orderOf (p : ZMod q)) :
    let A := linear_fixed_submodule Y ρ
    let B := linear_fixed_submodule ⊤ ρ
    Nat.card (A ⧸ B.comap A.subtype) =
      (if Y.map ρ = ⊥ ∧ ρ ≠ 1 then p ^ orderOf (p : ZMod q) else 1) := by
  classical
  let F := ZMod p
  let A := linear_fixed_submodule Y ρ
  let B := linear_fixed_submodule ⊤ ρ
  change Nat.card (A ⧸ B.comap A.subtype) = _
  by_cases hρ : ρ = 1
  · have hB : B = ⊤ := by
      change linear_fixed_submodule ⊤ ρ = ⊤
      rw [hρ]
      exact top_unique fun _ _ _ _ => rfl
    rw [hB, Submodule.comap_top, Nat.card_unique, if_neg (fun h => h.2 hρ)]
  have hB : B = ⊥ := linear_fixed_submodule_top_eq_bot_at_exact_degree hG hc ρ hd hρ
  rw [hB, Submodule.comap_bot, Submodule.ker_subtype, Nat.card_congr (Submodule.quotEquivOfEqBot _ rfl).toEquiv]
  by_cases hY : Y.map ρ = ⊥
  · have hA : A = ⊤ := by
      apply top_unique
      intro v _ y hy
      have hh : ρ y ∈ Y.map ρ := ⟨y, hy, rfl⟩
      rw [hY, Subgroup.mem_bot] at hh
      rw [hh]
      rfl
    have hdim : Module.finrank F V = orderOf (p : ZMod q) := by
      apply le_antisymm hd
      by_contra! h
      exact hρ (pgroup_linear_action_eq_one_of_small_degree hG hc
        (prime_not_dvd_pow_sub_one_of_lt_order h) ρ)
    let : Fintype V := Fintype.ofFinite _
    rw [if_pos ⟨hY, hρ⟩, show Nat.card A = Nat.card V from
      hA ▸ Nat.card_congr Submodule.topEquiv.toEquiv,
      Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card, hdim]
  · have hne : ρ.comp Y.subtype ≠ 1 := by
      intro he
      apply hY
      apply bot_unique
      rintro _ ⟨y, hy, rfl⟩
      exact Subgroup.mem_bot.mpr (DFunLike.congr_fun he (⟨y, hy⟩ : Y))
    have hfix := linear_fixed_submodule_top_eq_bot_at_exact_degree (hG.to_subgroup Y) hc
      (ρ.comp Y.subtype) hd hne
    have hA : A = ⊥ := by
      ext v
      rw [← hfix]
      exact ⟨fun hv g _ => hv g.val g.property, fun hv g hg => hv ⟨g, hg⟩ (Subgroup.mem_top _)⟩
    rw [if_neg (fun h => hY h.1), show Nat.card A = 1 from hA ▸ Nat.card_unique]

open Classical in
/-- Identify the source fiber with the inactive or active count at its exact coordinates. -/
theorem splitCoordinateMultiplicity_eq_if_of_lt_two_order {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : Module.finrank (ZMod p) (V ⧸ L) ≤ orderOf (p : ZMod q) ∨
      ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (z : SplitIntervalCoordinates Y ρ L) :
    let τ := quotientModuleAction (ρ.comp z.val.1.subtype) z.val.2
      (fun j => z.property.2.2 j.val j.property)
    splitCoordinateMultiplicity Y ρ L z =
      (if (Y.subgroupOf z.val.1).map τ = ⊥ ∧ τ ≠ 1 then p ^ orderOf (p : ZMod q) else 1) := by
  classical
  let J := z.val.1
  let D := z.val.2
  let τ := quotientModuleAction (ρ.comp J.subtype) D (fun j => z.property.2.2 j.val j.property)
  let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  have hJ := hG.to_subgroup J
  rcases hval with h | h
  · exact relative_fixed_quotient_card_eq_if_of_le_order hJ hc (Y.subgroupOf J) τ
      ((finrank_quotient_le_of_le z.property.2.1).trans h)
  · exact relative_fixed_quotient_card_eq_if_of_lt_two_order hJ hc (Y.subgroupOf J) τ
      (pgroup_subgroup_card_cast_ne_zero hJ hc ⊤)
      ((finrank_quotient_le_of_le z.property.2.1).trans_lt hd) h

/-- For a model with trivial bottom, it suffices to preserve a surviving
projected action whenever the original fiber has the larger multiplicity. -/
theorem splitCoordinateMultiplicity_le_of_surviving_action {G H V W : Type*}
    [Group G] [Finite G] [Group H] [Finite H]
    [AddCommGroup V] [Finite V] [AddCommGroup W] [Finite W]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (hG : IsPGroup q G) (hH : IsPGroup q H) (hc : p.Coprime q)
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (σ : H →* W ≃ₗ[ZMod p] W)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hd' : Module.finrank (ZMod p) (W ⧸ (⊥ : Submodule (ZMod p) W)) < 2 * orderOf (p : ZMod q))
    (hval' : Module.finrank (ZMod p) (W ⧸ (⊥ : Submodule (ZMod p) W)) ≤ orderOf (p : ZMod q) ∨
      ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (hval : Module.finrank (ZMod p) (V ⧸ L) ≤ orderOf (p : ZMod q) ∨
      ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (z : SplitIntervalCoordinates Y ρ L) (w : SplitIntervalCoordinates ⊥ σ ⊥)
    (hs :
      let τ := quotientModuleAction (ρ.comp z.val.1.subtype) z.val.2
        (fun j => z.property.2.2 j.val j.property)
      let τ' := quotientModuleAction (σ.comp w.val.1.subtype) w.val.2
        (fun j => w.property.2.2 j.val j.property)
      (Y.subgroupOf z.val.1).map τ = ⊥ → τ ≠ 1 → τ' ≠ 1) :
    splitCoordinateMultiplicity Y ρ L z ≤ splitCoordinateMultiplicity ⊥ σ ⊥ w := by
  classical
  rw [splitCoordinateMultiplicity_eq_if_of_lt_two_order hG hc Y ρ L hd hval z,
    splitCoordinateMultiplicity_eq_if_of_lt_two_order hH hc ⊥ σ ⊥ hd' hval' w]
  split
  · rename_i h
    rw [if_pos ⟨by rw [Subgroup.bot_subgroupOf, Subgroup.map_bot], hs h.1 h.2⟩]
  · split
    · exact Nat.one_le_pow _ p (Fact.out : p.Prime).pos
    · rfl

/-- Triviality descends from the saturated coefficient quotient to
each quotient by an invariant kernel intersection. -/
theorem coordinate_action_eq_one_of_saturated_eq_one {G V : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V] (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (z : SplitIntervalCoordinates Y ρ L) (hs : saturatedProjectionAction ρ L z.val.1 = 1) :
    quotientModuleAction (ρ.comp z.val.1.subtype) z.val.2
      (fun j => z.property.2.2 j.val j.property) = 1 := by
  let J := z.val.1
  let D := z.val.2
  let σ := ρ.comp J.subtype
  let hD (j : J) := z.property.2.2 j.val j.property
  let M := invariantSpan σ L
  let hM := invariantSpan_invariant σ L
  have hMD : M ≤ D := invariantSpan_le σ z.property.2.1 hD
  let τ₀ := quotientModuleAction σ M hM
  change τ₀ = 1 at hs
  let f := M.mapQ D LinearMap.id hMD
  ext j x
  obtain ⟨v, rfl⟩ := D.mkQ_surjective x
  change f (τ₀ j (M.mkQ v)) = f (M.mkQ v)
  rw [hs]
  rfl

/-- A surviving action in a larger fiber comes from a strictly higher
projection and survives saturation at that projection. -/
theorem splitCoordinate_active_projection {G V : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V] (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (z : SplitIntervalCoordinates Y ρ L) :
    let τ := quotientModuleAction (ρ.comp z.val.1.subtype) z.val.2
      (fun j => z.property.2.2 j.val j.property)
    (Y.subgroupOf z.val.1).map τ = ⊥ → τ ≠ 1 →
      Y < z.val.1 ∧ saturatedProjectionAction ρ L z.val.1 ≠ 1 := by
  let J := z.val.1
  let D := z.val.2
  let σ := ρ.comp J.subtype
  let hD (j : J) := z.property.2.2 j.val j.property
  let τ := quotientModuleAction σ D hD
  change (Y.subgroupOf J).map τ = ⊥ → τ ≠ 1 → Y < J ∧ saturatedProjectionAction ρ L J ≠ 1
  intro hbot hτ
  constructor
  · apply lt_of_le_of_ne z.property.1
    intro he
    have htop : Y.subgroupOf J = ⊤ := Subgroup.subgroupOf_eq_top.mpr (le_of_eq he.symm)
    refine hτ (MonoidHom.range_eq_bot_iff.mp ?_)
    rw [htop, ← MonoidHom.range_eq_map] at hbot
    exact hbot
  · exact fun hs => hτ (coordinate_action_eq_one_of_saturated_eq_one Y ρ L z hs)

set_option maxHeartbeats 1300000 in
/-- An injective coordinate comparison with larger fibers lifts to an
embedding of intervals preserving every relative index. -/
theorem split_interval_embedding_of_coordinate_comparison {G H V W : Type*}
    [Group G] [Finite G] [Group H] [Finite H]
    [AddCommGroup V] [Finite V] [AddCommGroup W] [Finite W]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (Y : Subgroup G) (Z : Subgroup H)
    (ρ : G →* V ≃ₗ[ZMod p] V) (σ : H →* W ≃ₗ[ZMod p] W)
    (L : Submodule (ZMod p) V) (M : Submodule (ZMod p) W)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hM : ∀ y ∈ Z, ∀ v ∈ M, σ y v ∈ M)
    (hi : ∀ J : Subgroup G, Y ≤ J → (Y.relIndex J : ZMod p) ≠ 0)
    (hi' : ∀ J : Subgroup H, Z ≤ J → (Z.relIndex J : ZMod p) ≠ 0)
    (η : SplitIntervalCoordinates Y ρ L ↪ SplitIntervalCoordinates Z σ M)
    (hr : ∀ z, Y.relIndex z.val.1 = Z.relIndex (η z).val.1)
    (hd : ∀ z, Module.finrank (ZMod p) z.val.2 - Module.finrank (ZMod p) L =
      Module.finrank (ZMod p) (η z).val.2 - Module.finrank (ZMod p) M)
    (hm : ∀ z, splitCoordinateMultiplicity Y ρ L z ≤ splitCoordinateMultiplicity Z σ M (η z)) :
    let B := splitCoordinateSubgroup Y ρ L hL
    let B' := splitCoordinateSubgroup Z σ M hM
    ∃ e : {K // B ≤ K} ↪ {K // B' ≤ K}, ∀ K, B'.relIndex (e K).val = B.relIndex K.val := by
  classical
  let B := splitCoordinateSubgroup Y ρ L hL
  let B' := splitCoordinateSubgroup Z σ M hM
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] G) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite (Multiplicative W ⋊[linearActionMulAut σ] H) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let g := splitIntervalCoordinates Y ρ L hL
  let g' := splitIntervalCoordinates Z σ M hM
  have hex (z : SplitIntervalCoordinates Y ρ L) :
      Nonempty ({K // g K = z} ↪ {K // g' K = η z}) := by
    let : Fintype {K // g K = z} := Fintype.ofFinite _
    let : Fintype {K // g' K = η z} := Fintype.ofFinite _
    apply Function.Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change Nat.card {K // splitIntervalCoordinates Y ρ L hL K = z} ≤
      Nat.card {K // splitIntervalCoordinates Z σ M hM K = η z}
    rw [card_splitIntervalCoordinates_fiber Y ρ L hL z (hi _ z.property.1),
      card_splitIntervalCoordinates_fiber Z σ M hM (η z) (hi' _ (η z).property.1)]
    exact hm z
  let f (z : SplitIntervalCoordinates Y ρ L) := (hex z).some
  let e := (Equiv.sigmaFiberEquiv g).symm.toEmbedding.trans
    ((η.sigmaMap f).trans (Equiv.sigmaFiberEquiv g').toEmbedding)
  refine ⟨e, fun K => ?_⟩
  have hcoord : g' (e K) = η (g K) := (f (g K) ⟨K, rfl⟩).property
  have hproj := congrArg (fun z : SplitIntervalCoordinates Z σ M => z.val.1) hcoord
  have hker := congrArg (fun z : SplitIntervalCoordinates Z σ M => z.val.2) hcoord
  change (e K).val.map SemidirectProduct.rightHom = (η (g K)).val.1 at hproj
  change splitKernelIntersection σ (e K).val = (η (g K)).val.2 at hker
  change B'.relIndex (e K).val = B.relIndex K.val
  rw [splitSubgroup_relIndex σ _ _ (e K).property, splitSubgroup_relIndex ρ _ _ K.property,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_kernelIntersection,
    splitCoordinateSubgroup_map_right, splitCoordinateSubgroup_map_right, hproj, hker]
  exact congrArg₂ (fun d j : ℕ => p ^ d * j) (hd (g K)).symm (hr (g K)).symm

/-- Assemble the projection map and the quotient-space coordinate maps
into an embedding that preserves projection index and kernel dimension. -/
theorem exists_coordinate_embedding_of_projection_and_kernel_maps {G H V W : Type*}
    [Group G] [Group H] [AddCommGroup V] [AddCommGroup W]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    [FiniteDimensional (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (σ : H →* W ≃ₗ[ZMod p] W)
    (L : Submodule (ZMod p) V)
    (π : {J : Subgroup G // Y ≤ J} ↪ Subgroup H)
    (ε : {J : Subgroup G // Y ≤ J} → (V ⧸ L) ≃ₗ[ZMod p] W)
    (hr : ∀ J, Y.relIndex J.val = Nat.card (π J))
    (hstable : ∀ z : SplitIntervalCoordinates Y ρ L,
      let J : {J : Subgroup G // Y ≤ J} := ⟨z.val.1, z.property.1⟩
      let D := (z.val.2.map L.mkQ).map (ε J).toLinearMap
      ∀ g ∈ π J, ∀ v ∈ D, σ g v ∈ D) :
    ∃ η : SplitIntervalCoordinates Y ρ L ↪ SplitIntervalCoordinates ⊥ σ ⊥,
      (∀ z, (η z).val.1 = π ⟨z.val.1, z.property.1⟩) ∧
      (∀ z, (η z).val.2 = (z.val.2.map L.mkQ).map (ε ⟨z.val.1, z.property.1⟩).toLinearMap) ∧
      (∀ z, Y.relIndex z.val.1 = (⊥ : Subgroup H).relIndex (η z).val.1) ∧
      ∀ z, Module.finrank (ZMod p) z.val.2 - Module.finrank (ZMod p) L =
        Module.finrank (ZMod p) (η z).val.2 - Module.finrank (ZMod p) (⊥ : Submodule (ZMod p) W) := by
  let f (z : SplitIntervalCoordinates Y ρ L) : SplitIntervalCoordinates ⊥ σ ⊥ :=
    ⟨(π ⟨z.val.1, z.property.1⟩, (z.val.2.map L.mkQ).map (ε ⟨z.val.1, z.property.1⟩).toLinearMap),
      bot_le, bot_le, hstable z⟩
  have hf : Function.Injective f := by
    intro x y he
    have h₁ := π.injective (congrArg (fun z : SplitIntervalCoordinates ⊥ σ ⊥ => z.val.1) he)
    have h₂ := congrArg (fun z : SplitIntervalCoordinates ⊥ σ ⊥ => z.val.2) he
    change (x.val.2.map L.mkQ).map (ε ⟨x.val.1, x.property.1⟩).toLinearMap =
      (y.val.2.map L.mkQ).map (ε ⟨y.val.1, y.property.1⟩).toLinearMap at h₂
    rw [h₁] at h₂
    have hm := Submodule.map_injective_of_injective (ε ⟨y.val.1, y.property.1⟩).injective h₂
    have hD := congrArg (fun D => D.comap L.mkQ) hm
    rw [Submodule.comap_map_eq, Submodule.comap_map_eq, Submodule.ker_mkQ,
      sup_eq_left.mpr x.property.2.1, sup_eq_left.mpr y.property.2.1] at hD
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h₁) hD)
  refine ⟨⟨f, hf⟩, fun _ => rfl, fun _ => rfl, fun z => ?_, fun z => ?_⟩
  · rw [Subgroup.relIndex_bot_left]
    exact hr ⟨z.val.1, z.property.1⟩
  · change _ = Module.finrank (ZMod p) ((z.val.2.map L.mkQ).map
      (ε ⟨z.val.1, z.property.1⟩).toLinearMap) - Module.finrank (ZMod p) (⊥ : Submodule (ZMod p) W)
    rw [finrank_bot, Nat.sub_zero, LinearEquiv.finrank_map_eq]
    have h := finrank_map_mkQ_add L z.val.2 z.property.2.1
    omega

/-- Trivial quotient actions give unit multiplicity. -/
theorem splitCoordinateMultiplicity_eq_one_of_quotient_action_eq_one {G V : Type*}
    [Group G] [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (z : SplitIntervalCoordinates Y ρ L)
    (ht : quotientModuleAction (ρ.comp z.val.1.subtype) z.val.2
      (fun g => z.property.2.2 g.val g.property) = 1) :
    splitCoordinateMultiplicity Y ρ L z = 1 := by
  let J := z.val.1
  let τ := quotientModuleAction (ρ.comp J.subtype) z.val.2 (fun g => z.property.2.2 g.val g.property)
  let A := linear_fixed_submodule (Y.subgroupOf J) τ
  have hU : (linear_fixed_submodule ⊤ τ).comap A.subtype = ⊤ := by
    have htop : linear_fixed_submodule ⊤ τ = ⊤ := by
      change τ = 1 at ht
      rw [ht]
      exact top_unique fun _ _ _ _ => rfl
    rw [htop, Submodule.comap_top]
  change Nat.card (A ⧸ (linear_fixed_submodule ⊤ τ).comap A.subtype) = 1
  rw [hU, Nat.card_unique]

/-- If every strictly higher projection has trivial saturated action,
the exact-size elementary direct product compares with the split interval. -/
theorem split_prime_power_projected_comparison_of_no_active_projection {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p q a : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hG : IsPGroup q G) (hi : Y.index = q ^ a) (hc : p.Coprime q)
    (hzero : ∀ J : Subgroup G, Y < J → saturatedProjectionAction ρ L J = 1) :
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
  by_cases he : Y = z.val.1
  · let : Fintype Y := Fintype.ofFinite _
    let : Fintype z.val.1 := Fintype.ofFinite _
    have hy := pgroup_subgroup_card_cast_ne_zero hG hc Y
    have hj := pgroup_subgroup_card_cast_ne_zero hG hc z.val.1
    have hR : linear_fixed_submodule Y ρ ⊓ (subgroup_average z.val.1 ρ).ker = ⊥ := by
      apply bot_unique
      intro v hv
      have hvf : v ∈ linear_fixed_submodule z.val.1 ρ := he ▸ hv.1
      have hav := subgroup_average_eq_self_of_fixed z.val.1 ρ hj v (fun g => hvf g.val g.property)
      simpa only [Submodule.mem_bot] using hav.symm.trans hv.2
    rw [splitCoordinateMultiplicity_eq_pow_image Y ρ L z hy hj, hR, Submodule.map_bot,
      finrank_bot, pow_zero]
  · exact splitCoordinateMultiplicity_eq_one_of_quotient_action_eq_one _ _ _ _
      (coordinate_action_eq_one_of_saturated_eq_one Y ρ L z
        (hzero _ (lt_of_le_of_ne z.property.1 he)))

set_option maxHeartbeats 1300000 in
/-- At a projection with active saturated action, one kernel map works
for every invariant intersection and preserves survival of the action. -/
theorem exists_active_projection_kernel_map {G H V W : Type*}
    [Group G] [Finite G] [Group H] [Finite H]
    [AddCommGroup V] [Finite V] [AddCommGroup W] [Finite W]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (hG : IsPGroup q G) (hH : IsPGroup q H) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (σ : H →* W ≃ₗ[ZMod p] W)
    (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hrank : Module.finrank (ZMod p) (V ⧸ L) = Module.finrank (ZMod p) W)
    (hρ : quotientModuleAction ρ (invariantSpan ρ L) (invariantSpan_invariant ρ L) ≠ 1)
    (hσ : σ ≠ 1) :
    ∃ e : (V ⧸ L) ≃ₗ[ZMod p] W, ∀ (D : Submodule (ZMod p) V) (_ : L ≤ D)
        (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D),
      let D' := (D.map L.mkQ).map e.toLinearMap
      ∃ hD' : ∀ g, ∀ v ∈ D', σ g v ∈ D',
        quotientModuleAction ρ D hD = 1 ↔ quotientModuleAction σ D' hD' = 1 := by
  let F := ZMod p
  let M := invariantSpan ρ L
  let hM := invariantSpan_invariant ρ L
  let τ := quotientModuleAction ρ M hM
  let f := L.mapQ M LinearMap.id (le_invariantSpan ρ L)
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  let : Fintype (⊤ : Subgroup H) := Fintype.ofFinite _
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨v, rfl⟩ := M.mkQ_surjective x
    exact ⟨L.mkQ v, rfl⟩
  have hcomp : f.comp L.mkQ = M.mkQ := by ext v; rfl
  have hker : f.ker = M.map L.mkQ := by
    change (L.mapQ M LinearMap.id (le_invariantSpan ρ L)).ker = _
    rw [Submodule.ker_mapQ, Submodule.comap_id]
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc (⊤ : Subgroup G)
  have hr' := pgroup_subgroup_card_cast_ne_zero hH hc (⊤ : Subgroup H)
  have hdeg := (finrank_quotient_le_of_le (le_invariantSpan ρ L)).trans_lt hd
  have hw := finrank_averaging_kernel_eq_order_of_lt_two_order hG τ hr hdeg hρ
  have hw' := finrank_averaging_kernel_eq_order_of_lt_two_order hH σ hr' (hrank ▸ hd) hσ
  obtain ⟨e, he⟩ := exists_equiv_transport_kernel_intersections f hf
    (isCompl_fixed_averaging_kernel ⊤ τ hr) (isCompl_fixed_averaging_kernel ⊤ σ hr') hrank
    (hw.trans hw'.symm)
  refine ⟨e, fun D hLD hD => ?_⟩
  have hMD := invariantSpan_le ρ hLD hD
  have hDq := invariant_map_mkQ ρ M D hM hD
  have hE := he (D.map L.mkQ) (hker.symm ▸ Submodule.map_mono (f := L.mkQ) hMD)
  rw [← Submodule.map_comp, hcomp] at hE
  have hdis := invariant_submodule_eq_fixed_or_sup_moving_of_lt_two_order hG τ hr hdeg
    (D.map M.mkQ) hDq
  have hstab := invariant_of_le_fixed_or_averaging_kernel_le σ ((D.map L.mkQ).map e.toLinearMap) (by
    rcases hdis with hfix | hmov
    · exact Or.inl (hE.1 (hfix.trans_le inf_le_right))
    · exact Or.inr (hE.2.mp (hmov.symm ▸ le_sup_right)))
  refine ⟨hstab, ?_⟩
  rw [quotient_action_eq_one_iff_saturated_moving_le ρ hr M D hMD hM hD,
    quotient_action_eq_one_iff_averaging_kernel_le σ hr' _ hstab]
  exact hE.2

/-- If saturation has absorbed a moving block, every model intersection
can be made to contain that block and hence has trivial quotient action. -/
theorem exists_absorbed_projection_kernel_map {G H V W : Type*}
    [Group G] [Group H] [Finite H] [AddCommGroup V] [Finite V]
    [AddCommGroup W] [Finite W]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (hH : IsPGroup q H) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (σ : H →* W ≃ₗ[ZMod p] W)
    (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) W < 2 * orderOf (p : ZMod q))
    (hrank : Module.finrank (ZMod p) (V ⧸ L) = Module.finrank (ZMod p) W)
    (hσ : σ ≠ 1)
    (hs : orderOf (p : ZMod q) ≤ Module.finrank (ZMod p) ((invariantSpan ρ L).map L.mkQ)) :
    ∃ e : (V ⧸ L) ≃ₗ[ZMod p] W, ∀ (D : Submodule (ZMod p) V)
        (_ : L ≤ D) (_ : ∀ g, ∀ v ∈ D, ρ g v ∈ D),
      let D' := (D.map L.mkQ).map e.toLinearMap
      ∃ hD' : ∀ g, ∀ v ∈ D', σ g v ∈ D',
        quotientModuleAction σ D' hD' = 1 := by
  let : Fintype (⊤ : Subgroup H) := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero hH hc (⊤ : Subgroup H)
  let A := (subgroup_average (⊤ : Subgroup H) σ).ker
  have hw : Module.finrank (ZMod p) A = orderOf (p : ZMod q) :=
    finrank_averaging_kernel_eq_order_of_lt_two_order hH σ hr hd hσ
  obtain ⟨e, he⟩ := exists_equiv_transport_absorbed_block ((invariantSpan ρ L).map L.mkQ) A hrank
    (hw.symm ▸ hs)
  refine ⟨e, fun D hLD hD => ?_⟩
  let D' := (D.map L.mkQ).map e.toLinearMap
  have hAD : A ≤ D' :=
    he.trans (Submodule.map_mono (Submodule.map_mono (invariantSpan_le ρ hLD hD)))
  let hstab := invariant_of_le_fixed_or_averaging_kernel_le σ D' (Or.inr hAD)
  exact ⟨hstab, (quotient_action_eq_one_iff_averaging_kernel_le σ hr D' hstab).mpr hAD⟩

/-- Transport the elementary cutoff flag to projections above a normal
bottom with cyclic quotient. The cutoff is measured in relative index. -/
theorem exists_relative_elementary_projection_flag_with_image {G H : Type*}
    [Group G] [Finite G] [Group H] {q a : ℕ} [Fact q.Prime]
    (Y : Subgroup G) [Y.Normal] [IsCyclic (G ⧸ Y)] (hi : Y.index = q ^ a)
    (j : Fin a) (ψ : Multiplicative (ZMod q) →* H) :
    ∃ π : {J : Subgroup G // Y ≤ J} ↪ Subgroup (Multiplicative (Fin a → ZMod q)),
      (∀ J, Nat.card (π J) = Y.relIndex J.val) ∧
        ∀ J, ((ψ.comp (elementary_coordinate (p := q) j)).comp (π J).subtype).range =
          if q ^ j.val < Y.relIndex J.val then ψ.range else ⊥ := by
  classical
  let : CommGroup (G ⧸ Y) := IsCyclic.commGroup
  have hQ : Nat.card (G ⧸ Y) = q ^ a := Y.index_eq_card.symm.trans hi
  obtain ⟨η, hc, hη⟩ := exists_elementary_projection_flag_with_image hQ j ψ
  let c := (QuotientGroup.comapMk'OrderIso Y).symm
  have hcard (J : {J : Subgroup G // Y ≤ J}) : Nat.card (c J) = Y.relIndex J.val := by
    change Nat.card (J.val.map (QuotientGroup.mk' Y)) = Y.relIndex J.val
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  refine ⟨c.toEquiv.toEmbedding.trans η, fun J => (hc _).trans (hcard J), fun J => ?_⟩
  change ((ψ.comp (elementary_coordinate (p := q) j)).comp (η (c J)).subtype).range =
    if q ^ j.val < Y.relIndex J.val then ψ.range else ⊥
  rw [← hcard J]
  exact hη (c J)

set_option maxHeartbeats 1800000 in
/-- Combine the kernel maps for one model into an embedding of
the original split interval that preserves every relative index. -/
theorem split_interval_embedding_of_matching_projection_actions {G H V W : Type*}
    [Group G] [Finite G] [Group H] [Finite H]
    [AddCommGroup V] [Finite V] [AddCommGroup W] [Finite W]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (hG : IsPGroup q G) (hH : IsPGroup q H) (hc : p.Coprime q)
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (σ : H →* W ≃ₗ[ZMod p] W)
    (L : Submodule (ZMod p) V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hi : Y.index = q ^ a) (hcard : Nat.card H = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hrank : Module.finrank (ZMod p) (V ⧸ L) = Module.finrank (ZMod p) W)
    (hval : Module.finrank (ZMod p) (V ⧸ L) ≤ orderOf (p : ZMod q) ∨
      ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (π : {J : Subgroup G // Y ≤ J} ↪ Subgroup H)
    (hr : ∀ J, Nat.card (π J) = Y.relIndex J.val)
    (hdetect : ∀ J : {J : Subgroup G // Y ≤ J}, Y < J.val →
      saturatedProjectionAction ρ L J.val ≠ 1 → σ.comp (π J).subtype ≠ 1)
    (habsorb : ∀ J : {J : Subgroup G // Y ≤ J}, σ.comp (π J).subtype ≠ 1 →
      saturatedProjectionAction ρ L J.val = 1 →
        orderOf (p : ZMod q) ≤ Module.finrank (ZMod p)
          ((invariantSpan (ρ.comp J.val.subtype) L).map L.mkQ)) :
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ e : {K // B ≤ K} ↪ Subgroup (Multiplicative W ⋊[linearActionMulAut σ] H),
      ∀ K, Nat.card (e K) = B.relIndex K.val := by
  classical
  let F := ZMod p
  let E' := Multiplicative W ⋊[linearActionMulAut σ] H
  let I := {J : Subgroup G // Y ≤ J}
  let A (J : I) := ρ.comp J.val.subtype
  let T (J : I) := σ.comp (π J).subtype
  have hex (J : I) : ∃ e : (V ⧸ L) ≃ₗ[F] W, ∀ (D : Submodule F V) (_ : L ≤ D)
        (hD : ∀ g, ∀ v ∈ D, A J g v ∈ D),
      let D' := (D.map L.mkQ).map e.toLinearMap
      ∃ hD' : ∀ g, ∀ v ∈ D', T J g v ∈ D',
        (Y.subgroupOf J.val).map (quotientModuleAction (A J) D hD) = ⊥ →
        quotientModuleAction (A J) D hD ≠ 1 → quotientModuleAction (T J) D' hD' ≠ 1 := by
    by_cases ht : T J = 1
    · let e : (V ⧸ L) ≃ₗ[F] W := LinearEquiv.ofFinrankEq _ _ hrank
      refine ⟨e, fun D hLD hD => ⟨fun g v hv => ?_, ?_⟩⟩
      · rw [ht]
        exact hv
      · intro hY hact
        let z : SplitIntervalCoordinates Y ρ L :=
          ⟨(J.val, D), J.property, hLD, fun g hg => hD ⟨g, hg⟩⟩
        obtain ⟨hJ, ha⟩ := splitCoordinate_active_projection Y ρ L z hY hact
        exact (hdetect J hJ ha ht).elim
    by_cases ha : saturatedProjectionAction ρ L J.val = 1
    · have hsat := habsorb J ht ha
      obtain ⟨e, he⟩ := exists_absorbed_projection_kernel_map (hH.to_subgroup (π J)) hc (A J) (T J)
        L (hrank ▸ hd) hrank ht hsat
      refine ⟨e, fun D hLD hD => ?_⟩
      obtain ⟨hD', _⟩ := he D hLD hD
      refine ⟨hD', fun hY hact => ?_⟩
      let z : SplitIntervalCoordinates Y ρ L :=
        ⟨(J.val, D), J.property, hLD, fun g hg => hD ⟨g, hg⟩⟩
      exact ((splitCoordinate_active_projection Y ρ L z hY hact).2 ha).elim
    · obtain ⟨e, he⟩ := exists_active_projection_kernel_map (hG.to_subgroup J.val)
        (hH.to_subgroup (π J)) hc (A J) (T J) L hd hrank ha ht
      refine ⟨e, fun D hLD hD => ?_⟩
      obtain ⟨hD', hiff⟩ := he D hLD hD
      exact ⟨hD', fun _ hact ht' => hact (hiff.mpr ht')⟩
  choose ε hε using hex
  have hm (z : SplitIntervalCoordinates Y ρ L) :=
    hε ⟨z.val.1, z.property.1⟩ z.val.2 z.property.2.1 (fun g => z.property.2.2 g.val g.property)
  choose hstable hsurv using hm
  obtain ⟨η, hη₁, hη₂, hηr, hηd⟩ :=
    exists_coordinate_embedding_of_projection_and_kernel_maps Y ρ σ L π ε
      (fun J => (hr J).symm) (fun z g hg => hstable z ⟨g, hg⟩)
  have hd' : Module.finrank F (W ⧸ (⊥ : Submodule F W)) < 2 * orderOf (p : ZMod q) := by
    have hh := (⊥ : Submodule F W).finrank_quotient_add_finrank
    rw [finrank_bot, add_zero, ← hrank] at hh
    exact hh.symm ▸ hd
  have hdom (z : SplitIntervalCoordinates Y ρ L) :
      splitCoordinateMultiplicity Y ρ L z ≤ splitCoordinateMultiplicity ⊥ σ ⊥ (η z) := by
    have hval' : Module.finrank F (W ⧸ (⊥ : Submodule F W)) ≤ orderOf (p : ZMod q) ∨
        ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1 := by
      have hh := (⊥ : Submodule F W).finrank_quotient_add_finrank
      rw [finrank_bot, add_zero, ← hrank] at hh
      rwa [hh]
    apply splitCoordinateMultiplicity_le_of_surviving_action hG hH hc Y ρ L σ hd hd' hval' hval z (η z)
    have hη : (η z).val = (π ⟨z.val.1, z.property.1⟩,
      (z.val.2.map L.mkQ).map (ε ⟨z.val.1, z.property.1⟩).toLinearMap) :=
      Prod.ext (hη₁ z) (hη₂ z)
    generalize hy : η z = w at hη ⊢
    obtain ⟨w, hw⟩ := w
    dsimp at hη
    subst w
    exact hsurv z
  let h0 : ∀ y ∈ (⊥ : Subgroup H), ∀ v ∈ (⊥ : Submodule F W), σ y v ∈ (⊥ : Submodule F W) :=
    fun y _ v hv => by
      have hz : v = 0 := by simpa only [Submodule.mem_bot] using hv
      rw [hz, map_zero]
      exact Submodule.zero_mem _
  have hi' : (⊥ : Subgroup H).index = q ^ a := Subgroup.index_bot.trans hcard
  obtain ⟨f, hf⟩ := split_interval_embedding_of_coordinate_comparison Y ⊥ ρ σ L ⊥ hL h0
    (relIndex_cast_ne_zero_of_coprime_prime_power Y hi hc)
    (relIndex_cast_ne_zero_of_coprime_prime_power ⊥ hi' hc) η hηr hηd hdom
  have hb : splitCoordinateSubgroup (⊥ : Subgroup H) σ (⊥ : Submodule F W) h0 = (⊥ : Subgroup E') := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hx₁, hx₂⟩
      have hx₀ : Multiplicative.toAdd x.left = 0 := by simpa only [Submodule.mem_bot] using hx₁
      exact Subgroup.mem_bot.mpr (SemidirectProduct.ext (congrArg Multiplicative.ofAdd hx₀)
        (Subgroup.mem_bot.mp hx₂))
    · intro hx
      rw [Subgroup.mem_bot.mp hx]
      exact Subgroup.one_mem _
  refine ⟨f.trans ⟨Subtype.val, Subtype.val_injective⟩, fun K => ?_⟩
  change Nat.card (f K).val = (splitCoordinateSubgroup Y ρ L hL).relIndex K.val
  simpa only [hb, Subgroup.relIndex_bot_left] using hf K

set_option maxHeartbeats 1300000 in
/-- Build one padded elementary action whose restrictions are active
exactly at the designated relative-index cutoff. -/
theorem exists_padded_cutoff_model {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (Y : Subgroup G) [Y.Normal] [IsCyclic (G ⧸ Y)] (hi : Y.index = q ^ a)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (J : Subgroup G) (hJ : saturatedProjectionAction ρ L J ≠ 1) (j : Fin a) :
    let F := ZMod p
    let H := Multiplicative (Fin a → ZMod q)
    let Q := V ⧸ invariantSpan (ρ.comp J.subtype) L
    let W := Q × (Fin (Module.finrank F (V ⧸ L) - Module.finrank F Q) → F)
    ∃ (σ : H →* W ≃ₗ[F] W) (π : {K : Subgroup G // Y ≤ K} ↪ Subgroup H),
      Module.finrank F (V ⧸ L) = Module.finrank F W ∧
      (∀ K, Nat.card (π K) = Y.relIndex K.val) ∧
      ∀ K, σ.comp (π K).subtype ≠ 1 ↔ q ^ j.val < Y.relIndex K.val := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let Q := V ⧸ M
  let P := Fin (Module.finrank F (V ⧸ L) - Module.finrank F Q) → F
  let : Finite Q := Finite.of_surjective M.mkQ M.mkQ_surjective
  have hdim := finrank_quotient_le_of_le (le_invariantSpan (ρ.comp J.subtype) L)
  obtain ⟨ψ, hψ, _⟩ := exists_prime_image_action_of_lt_two_order (hG.to_subgroup J) hc
    (hdim.trans_lt hd) hval (saturatedProjectionAction ρ L J) hJ
  let ψ' := actionWithTrivialFactor (P := P) ψ
  have he : ψ' ≠ 1 := by
    intro ht
    have hz : (Multiplicative.ofAdd (1 : ZMod q)) = 1 := by
      apply hψ
      apply LinearEquiv.ext
      intro v
      have hh := DFunLike.congr_fun ht (Multiplicative.ofAdd (1 : ZMod q))
      have hp := congrArg Prod.fst (DFunLike.congr_fun hh (v, (0 : P)))
      change ψ (Multiplicative.ofAdd (1 : ZMod q)) v = v at hp
      rw [ψ.map_one]
      exact hp
    exact one_ne_zero (show (1 : ZMod q) = 0 from hz)
  obtain ⟨π, hcard, hπ⟩ := exists_relative_elementary_projection_flag_with_image Y hi j ψ'
  refine ⟨ψ'.comp (elementary_coordinate (p := q) j), π,
    (finrank_with_trivial_padding hdim).symm, hcard, fun K => ?_⟩
  let t := (ψ'.comp (elementary_coordinate (p := q) j)).comp (π K).subtype
  have hiff : t.range = ⊥ ↔ t = 1 := MonoidHom.range_eq_bot_iff
  change t ≠ 1 ↔ _
  refine hiff.not.symm.trans ?_
  rw [show t.range = _ from hπ K]
  by_cases hk : q ^ j.val < Y.relIndex K.val
  · rw [if_pos hk]
    exact iff_of_true (fun hb => he (MonoidHom.range_eq_bot_iff.mp hb)) hk
  · rw [if_neg hk]
    exact iff_of_false (fun h => h rfl) hk

/-- Subgroups of a finite cyclic prime-power group form a chain. -/
theorem cyclic_prime_power_subgroups_le_or_le {Q : Type*}
    [Group Q] [Finite Q] [IsCyclic Q] {q a : ℕ} [Fact q.Prime]
    (hQ : Nat.card Q = q ^ a) (J K : Subgroup Q) : J ≤ K ∨ K ≤ J := by
  classical
  let : CommGroup Q := IsCyclic.commGroup
  let : Fintype Q := Fintype.ofFinite _
  have hq : q.Prime := Fact.out
  have hle (U V : Subgroup Q) (hd : Nat.card U ∣ Nat.card V) : U ≤ V := by
    let T := (powMonoidHom (α := Q) (Nat.card V)).ker
    have hc : Nat.card T ≤ Nat.card V := by
      change Nat.card {x : Q // x ^ Nat.card V = 1} ≤ Nat.card V
      let : Fintype {x : Q // x ^ Nat.card V = 1} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact IsCyclic.card_pow_eq_one_le (α := Q) (Nat.card_pos (α := V))
    have hv : V ≤ T := fun x hx =>
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : V)))
    have he : V = T := Subgroup.eq_of_le_of_card_ge hv hc
    rw [he]
    intro x hx
    have hx' : x ^ Nat.card U = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : U)))
    obtain ⟨k, hk⟩ := hd
    change x ^ Nat.card V = 1
    rw [hk, pow_mul, hx', one_pow]
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hq).mp (hQ ▸ J.card_subgroup_dvd_card)
  obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hq).mp (hQ ▸ K.card_subgroup_dvd_card)
  rcases le_total s t with h | h
  · exact Or.inl (hle J K (by rw [hs, ht]; exact Nat.pow_dvd_pow q h))
  · exact Or.inr (hle K J (by rw [ht, hs]; exact Nat.pow_dvd_pow q h))

/-- The projections over a normal bottom form a chain when the quotient
is cyclic of prime-power order. -/
theorem projections_le_or_le_of_cyclic_prime_power_quotient {G : Type*}
    [Group G] [Finite G] {q a : ℕ} [Fact q.Prime]
    (Y : Subgroup G) [Y.Normal] [IsCyclic (G ⧸ Y)] (hi : Y.index = q ^ a)
    (J K : Subgroup G) (hJ : Y ≤ J) (hK : Y ≤ K) : J ≤ K ∨ K ≤ J := by
  let c := (QuotientGroup.comapMk'OrderIso Y).symm
  have hc : Nat.card (G ⧸ Y) = q ^ a := Y.index_eq_card.symm.trans hi
  rcases cyclic_prime_power_subgroups_le_or_le hc (c ⟨J, hJ⟩) (c ⟨K, hK⟩) with h | h
  · exact Or.inl (c.le_iff_le.mp h)
  · exact Or.inr (c.le_iff_le.mp h)

set_option maxHeartbeats 1800000 in
/-- In the first active degree range a split interval with a cyclic
projected quotient admits an exact-order comparison preserving all relative indices. -/
theorem split_prime_power_cyclic_comparison_of_lt_two_order {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (Y : Subgroup G) [Y.Normal] [IsCyclic (G ⧸ Y)] (hi : Y.index = q ^ a)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1) :
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K // B ≤ K} ↪ Subgroup D, ∀ K, Nat.card (e K) = B.relIndex K.val := by
  classical
  let F := ZMod p
  let B := splitCoordinateSubgroup Y ρ L hL
  let H := Multiplicative (Fin a → ZMod q)
  by_cases ha : ∃ J : Subgroup G, Y < J ∧ saturatedProjectionAction ρ L J ≠ 1
  · obtain ⟨j, hcut⟩ := exists_saturated_projection_cut hG hc Y hi ρ L
      (projections_le_or_le_of_cyclic_prime_power_quotient Y hi) ha
    obtain ⟨J, _, hJ⟩ := ha
    let M := invariantSpan (ρ.comp J.subtype) L
    let Q := V ⧸ M
    let W := Q × (Fin (Module.finrank F (V ⧸ L) - Module.finrank F Q) → F)
    let : Finite Q := Finite.of_surjective M.mkQ M.mkQ_surjective
    obtain ⟨σ, π, hrank, hr, hπ⟩ := exists_padded_cutoff_model hG hc Y hi ρ L hd hval J hJ j
    have hcard : Nat.card H = q ^ a := by
      change Nat.card (Fin a → ZMod q) = q ^ a
      rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card]
    have hH : IsPGroup q H := IsPGroup.iff_card.mpr ⟨a, hcard⟩
    obtain ⟨e, he⟩ := split_interval_embedding_of_matching_projection_actions hG hH hc Y ρ σ L hL hi hcard
      hd hrank (Or.inr hval) π hr
      (fun J hJ ha => (hπ J).mpr ((hcut J.val J.property).1 hJ ha))
      (fun J ht ha => (hcut J.val J.property).2 ((hπ J).mp ht) ha)
    let D := Multiplicative W ⋊[linearActionMulAut σ] H
    refine ⟨D, inferInstance, ?_, e, he⟩
    let : Fintype W := Fintype.ofFinite _
    have hW : Nat.card W = p ^ (Module.finrank F V - Module.finrank F L) := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card, ← hrank]
      congr 1
      have hh := L.finrank_quotient_add_finrank
      dsimp [F] at hh ⊢
      omega
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hcard,
      ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
      splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
      Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
      Subgroup.relIndex_top_right, hi]
    have htop : splitKernelIntersection ρ (⊤ : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) = ⊤ := by
      ext x
      simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
    rw [htop, finrank_top]
    exact congrArg (· * q ^ a) hW
  · obtain ⟨hcard, e, he⟩ := split_prime_power_projected_comparison_of_no_active_projection
      Y ρ L hL hG hi hc (fun J hJ => by
        by_contra ht
        exact ha ⟨J, hJ, ht⟩)
    exact ⟨Multiplicative (V ⧸ L) × H, inferInstance, hcard, e, he⟩

/-- The cyclic first-active-degree comparison survives the canonical
Sylow restriction when the restricted projected quotient is cyclic. -/
theorem coprime_prime_power_cyclic_comparison_of_lt_two_order {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (P : Sylow q G)
    (hcyc :
      let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
      ∃ _ : Y.Normal, IsCyclic ((P : Subgroup G) ⧸ Y))
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  obtain ⟨hYN, hYC⟩ := hcyc
  let : Y.Normal := hYN
  let : IsCyclic ((P : Subgroup G) ⧸ Y) := hYC
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  obtain ⟨hL, hidx, e, he⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, f, hf⟩ :=
    split_prime_power_cyclic_comparison_of_lt_two_order P.isPGroup' hc Y hy ρ L hL hd hval
  exact ⟨D, inferInstance, hcard.trans hidx, e.trans f, fun K => (hf (e K)).trans (he K)⟩

/-- A Sylow subgroup surjects on a normal quotient of the same
prime-power index, identifying its restricted quotient with that quotient. -/
theorem sylow_restricted_quotient_cyclic {G : Type*} [Group G] [Finite G]
    {q a : ℕ} [Fact q.Prime] (Y : Subgroup G) [Y.Normal] [IsCyclic (G ⧸ Y)]
    (hi : Y.index = q ^ a) (P : Sylow q G) :
    let Y' := Y.subgroupOf (P : Subgroup G)
    ∃ _ : Y'.Normal, IsCyclic ((P : Subgroup G) ⧸ Y') := by
  let Y' := Y.subgroupOf (P : Subgroup G)
  let f := (QuotientGroup.mk' Y).comp (P : Subgroup G).subtype
  have hk : f.ker = Y' := by
    ext x
    change QuotientGroup.mk' Y x.val = 1 ↔ x.val ∈ Y
    exact QuotientGroup.eq_one_iff x.val
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Y x
    obtain ⟨u, hu, y, hy, rfl⟩ := sylow_transitive Y hi P g
    refine ⟨⟨u, hu⟩, ?_⟩
    change QuotientGroup.mk' Y u = QuotientGroup.mk' Y (u * y)
    have hy' : QuotientGroup.mk' Y y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
    rw [map_mul, hy', mul_one]
  let hN : Y'.Normal := hk ▸ MonoidHom.normal_ker f
  refine ⟨hN, ?_⟩
  let e := (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)
  exact isCyclic_of_surjective e.symm e.symm.surjective

/-- The unreduced extension has the same comparison when the projected
bottom is normal with cyclic quotient in the ambient acting group. -/
theorem coprime_prime_power_comparison_of_normal_cyclic_projection {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    [(B.map S.rightHom).Normal] [IsCyclic (G ⧸ B.map S.rightHom)]
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let P : Sylow q G := Classical.choice inferInstance
  exact coprime_prime_power_cyclic_comparison_of_lt_two_order S B hi hc P
    (sylow_restricted_quotient_cyclic (B.map S.rightHom) hi P) hd hval

/-- If the invariant bottom sees the nontrivial prime-order action, each
larger projection has the same image on the coefficient quotient. -/
theorem range_restrict_eq_of_nontrivial_prime_image {G A : Type*}
    [Group G] [Finite G] [Group A] {q : ℕ} [Fact q.Prime]
    (τ : G →* A) (hτ : Nat.card τ.range = q) (Y : Subgroup G)
    (hY : τ.comp Y.subtype ≠ 1) :
    (τ.comp Y.subtype).range = τ.range := by
  let : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  let T := Y.map τ
  have he : (τ.comp Y.subtype).range = T := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hle : T ≤ τ.range := by
    rintro x ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  have hd := Subgroup.card_dvd_of_le hle
  rw [hτ] at hd
  rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp hd with hh | hh
  · have hb := Subgroup.card_eq_one.mp hh
    exact (hY (MonoidHom.range_eq_bot_iff.mp (he.trans hb))).elim
  · exact he.trans (Subgroup.eq_of_le_of_card_ge hle (hτ.trans hh.symm).le)

set_option maxHeartbeats 1300000 in
/-- For an invariant bottom intersection and a nontrivial bottom action
in the first active degree range, every fiber has size one. This handles
arbitrary projected quotients, including nonnormal projected bottoms. -/
theorem split_prime_power_comparison_of_invariant_active_bottom {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p q a : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hG : IsPGroup q G) (hi : Y.index = q ^ a) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let F := ZMod p
  let τ := quotientModuleAction ρ L hL
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hcτ : Nat.card τ.range = q := by
    rcases pgroup_linear_action_card_eq_one_or_prime_of_lt_two_order hG hc hd hval τ with h | h
    · have hτ : τ = 1 := MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp h)
      exact (hY (by change τ.comp Y.subtype = 1; rw [hτ]; rfl)).elim
    · exact h
  have hr := range_restrict_eq_of_nontrivial_prime_image τ hcτ Y hY
  let Q := Multiplicative (Fin a → ZMod q)
  have hQ : Nat.card Q = Y.index := by
    change Nat.card (Fin a → ZMod q) = Y.index
    rw [hi, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card]
  obtain ⟨e, he⟩ := prime_power_interval_rank_embedding Y hi
  refine split_interval_embedding_of_sections Y ρ L (fun g _ => hL g) hQ e he ?_
  refine split_interval_sections_of_multiplicity_one Y ρ L (fun g _ => hL g)
    (relIndex_cast_ne_zero_of_coprime_prime_power Y hi hc) ?_
  intro z
  rw [splitCoordinateMultiplicity_eq_if_of_lt_two_order hG hc Y ρ L hd (Or.inr hval) z]
  split
  · rename_i h
    exfalso
    apply h.2
    let J := z.val.1
    let D := z.val.2
    let θ := quotientModuleAction (ρ.comp J.subtype) D (fun g => z.property.2.2 g.val g.property)
    change θ = 1
    ext g x
    obtain ⟨v, rfl⟩ := D.mkQ_surjective x
    have hg : τ g.val ∈ (τ.comp Y.subtype).range := hr.symm ▸ (show τ g.val ∈ τ.range from ⟨g.val, rfl⟩)
    obtain ⟨y, hy⟩ := hg
    let y' : J := ⟨y.val, z.property.1 y.property⟩
    have hy' : θ y' ∈ (Y.subgroupOf J).map θ := ⟨y', y.property, rfl⟩
    have hbot : (Y.subgroupOf J).map θ = ⊥ := h.1
    have hyθ : θ y' = 1 := Subgroup.mem_bot.mp (hbot ▸ hy')
    have hv : L.mkQ (ρ y.val v) = L.mkQ (ρ g.val v) := DFunLike.congr_fun hy (L.mkQ v)
    let f := L.mapQ D LinearMap.id z.property.2.1
    have hf : θ y' (D.mkQ v) = θ g (D.mkQ v) := congrArg f hv
    rw [hyθ] at hf
    exact hf.symm
  · rfl

/-- Lift the invariant active-bottom comparison through a Sylow restriction. -/
theorem coprime_prime_power_comparison_of_invariant_active_bottom {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (P : Sylow q G)
    (hdata :
      let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      ∃ hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L, (quotientModuleAction ρ L hL).comp Y.subtype ≠ 1)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  obtain ⟨hL, hY⟩ := hdata
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  obtain ⟨_, hidx, e, he⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨hcard, f, hf⟩ :=
    split_prime_power_comparison_of_invariant_active_bottom Y ρ L hL P.isPGroup' hy hc hd hval hY
  exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance,
    hcard.trans hidx, e.trans f, fun K => (hf (e K)).trans (he K)⟩

/-- Quotienting by a normal subgroup of the character kernel preserves
whether each projection lies in that kernel. -/
theorem character_quotient_mark_iff {G A : Type*} [Group G] [Group A]
    (χ : G →* A) (N J : Subgroup G) [N.Normal] (hN : N ≤ χ.ker) :
    J.map (QuotientGroup.mk' N) ≤ (QuotientGroup.lift N χ hN).ker ↔ J ≤ χ.ker := by
  constructor
  · intro h x hx
    exact h ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h hx

/-- A nontrivial normal subgroup of a finite prime-power group contains
a prime-order subgroup central in the ambient group. -/
theorem exists_central_prime_layer_le_normal {G : Type*} [Group G] [Finite G]
    {q : ℕ} [Fact q.Prime] (hG : IsPGroup q G) (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊥) :
    ∃ C : Subgroup G, C ≤ N ∧ C ≤ Subgroup.center G ∧ Nat.card C = q := by
  let : Nontrivial N := (N.one_lt_card_iff_ne_bot.mpr hN |> Finite.one_lt_card_iff_nontrivial.mp)
  obtain ⟨n, hn, hcard⟩ := (hG.to_subgroup N).nontrivial_iff_card.mp inferInstance
  have hdvd : q ∣ Nat.card N := hcard.symm ▸ dvd_pow_self q hn.ne'
  have hone : (1 : N) ∈ MulAction.fixedPoints (ConjAct G) N := fun g => smul_one g
  obtain ⟨x, hx, hx1⟩ :=
    (hG.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point N hdvd hone
  have hxz : x.val ∈ Subgroup.center G := by
    have hxf : x.val ∈ MulAction.fixedPoints (ConjAct G) G :=
      fun g => congrArg Subtype.val (hx g)
    rwa [ConjAct.fixedPoints_eq_center] at hxf
  let M := N ⊓ Subgroup.center G
  let : Nontrivial M := ⟨⟨1, ⟨x.val, x.property, hxz⟩, fun h =>
    hx1 (Subtype.ext (congrArg (fun y : M => y.val) h))⟩⟩
  obtain ⟨D, _, hD⟩ := exists_central_prime_layer (hG.to_subgroup M)
  let C := D.map M.subtype
  have hCM : C ≤ M := by
    rintro y ⟨z, _, rfl⟩
    exact z.property
  exact ⟨C, hCM.trans inf_le_left, hCM.trans inf_le_right,
    (Nat.card_congr (D.equivMapOfInjective M.subtype Subtype.val_injective).toEquiv).symm.trans hD⟩

/-- If the character is bijective on a central section, that section
splits off as a direct factor and the other factor is the character kernel. -/
theorem exists_mulEquiv_kernel_prod_of_central_character_section {G A : Type*}
    [Group G] [Group A] (χ : G →* A) (N : Subgroup G) (hN : N ≤ Subgroup.center G)
    (hχ : Function.Bijective (χ.comp N.subtype)) :
    ∃ e : (χ.ker × N) ≃* G, ∀ x, e x = x.1.val * x.2.val := by
  let f : (χ.ker × N) →* G :=
    { toFun := fun x => x.1.val * x.2.val
      map_one' := one_mul 1
      map_mul' := by
        intro x y
        change (x.1.val * y.1.val) * (x.2.val * y.2.val) =
          (x.1.val * x.2.val) * (y.1.val * y.2.val)
        have hxy := (Subgroup.mem_center_iff.mp (hN x.2.property)) y.1.val
        calc
          _ = x.1.val * ((y.1.val * x.2.val) * y.2.val) := by simp only [mul_assoc]
          _ = _ := by rw [hxy]; simp only [mul_assoc] }
  have hmap (x : χ.ker × N) : χ (f x) = χ x.2.val := by
    change χ (x.1.val * x.2.val) = _
    rw [map_mul, MonoidHom.mem_ker.mp x.1.property, one_mul]
  have hi : Function.Injective f := by
    intro x y h
    have hxy : x.2 = y.2 := hχ.1 ((hmap x).symm.trans ((congrArg χ h).trans (hmap y)))
    have hh : x.1.val * x.2.val = y.1.val * x.2.val := by
      change x.1.val * x.2.val = y.1.val * y.2.val at h
      simpa only [hxy] using h
    exact Prod.ext (Subtype.ext (mul_right_cancel hh)) hxy
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨n, hn⟩ := hχ.2 (χ g)
    have hgn : g * n.val⁻¹ ∈ χ.ker := by
      change χ (g * n.val⁻¹) = 1
      change χ n.val = χ g at hn
      rw [map_mul, map_inv, hn, mul_inv_cancel]
    exact ⟨(⟨g * n.val⁻¹, hgn⟩, n), inv_mul_cancel_right _ _⟩
  exact ⟨MulEquiv.ofBijective f ⟨hi, hs⟩, fun _ => rfl⟩

/-- If a central prime layer maps bijectively through the character,
one lift in every avoiding fiber is in the character kernel. The other
lifts therefore have the sharper bound obtained by removing that lift. -/
theorem central_character_active_avoiding_fiber_bound {G : Type u} {A : Type v}
    [Group G] [Finite G] [Group A]
    (χ : G →* A) (H N : Subgroup G) [N.Normal]
    (hH : H ≤ χ.ker) (hN : N ≤ Subgroup.center G)
    (hχ : Function.Bijective (χ.comp N.subtype))
    (J : Subgroup (G ⧸ N)) (hHJ : H.map (QuotientGroup.mk' N) ≤ J)
    {p k : ℕ} (hp : p.Prime) (hpN : Nat.card N = p)
    (hi : (H.map (QuotientGroup.mk' N)).relIndex J = p ^ k) :
    Nat.card {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N ∧ ¬ K ≤ χ.ker} ≤ p ^ k - 1 := by
  let f := QuotientGroup.mk' N
  let B := J.comap f ⊓ χ.ker
  have hHB : H ≤ B := fun x hx => ⟨hHJ ⟨x, hx, rfl⟩, hH hx⟩
  have hBN : Disjoint B N := by
    rw [Subgroup.disjoint_def]
    intro x hx hxN
    have hh : (χ.comp N.subtype) ⟨x, hxN⟩ = (χ.comp N.subtype) 1 :=
      (MonoidHom.mem_ker.mp hx.2).trans (map_one _).symm
    exact congrArg Subtype.val (hχ.1 hh)
  have hBJ : B.map f = J := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.1
    · intro y hy
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
      obtain ⟨n, hn⟩ := hχ.2 (χ x)
      have hn₁ : f n.val = 1 := (QuotientGroup.eq_one_iff n.val).mpr n.property
      have hxf : f (x * n.val⁻¹) = f x := by rw [map_mul, map_inv, hn₁, inv_one, mul_one]
      have hχn : χ n.val = χ x := hn
      have hxJ : f (x * n.val⁻¹) ∈ J := hxf.symm ▸ hy
      refine ⟨x * n.val⁻¹, ⟨hxJ, ?_⟩, hxf⟩
      change χ (x * n.val⁻¹) = 1
      rw [map_mul, map_inv, hχn, mul_inv_cancel]
  let S := {K : Subgroup G // H ≤ K ∧ K.map f = J ∧ Disjoint K N ∧ ¬ K ≤ χ.ker}
  let T := {K : Subgroup G // H ≤ K ∧ K.map f = J ∧ Disjoint K N}
  let u : Option S → T := fun s => s.elim ⟨B, hHB, hBJ, hBN⟩
    (fun K => ⟨K.val, K.property.1, K.property.2.1, K.property.2.2.1⟩)
  have hu : Function.Injective u := by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some K =>
        have hh : B = K.val := congrArg Subtype.val he
        exact (K.property.2.2.2 (hh ▸ inf_le_right)).elim
    | some K =>
      cases y with
      | none =>
        have hh : K.val = B := congrArg Subtype.val he
        exact (K.property.2.2.2 (hh.symm ▸ inf_le_right)).elim
      | some K' =>
        exact congrArg some (Subtype.ext (congrArg (fun z : T => z.val) he))
  have hbound := (Nat.card_le_card_of_injective u hu).trans
    (central_quotient_fiber_bound H N hN J hp hi)
  have hOne : Nat.card (PUnit : Type) = 1 := Nat.card_unique
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} S), Nat.card_sum, hOne, hpN] at hbound
  change Nat.card S ≤ _
  omega

/-- At a central layer detected by the character, compare active
higher-rank avoiding lifts and lower-rank lifts containing the layer. -/
theorem central_character_active_successor_rank_upper {G : Type u} {A : Type v}
    [Group G] [Finite G] [Group A]
    (χ : G →* A) (H N : Subgroup G) [N.Normal]
    (hH : H ≤ χ.ker) (hN : N ≤ Subgroup.center G) (hHN : ¬ N ≤ H)
    (hχ : Function.Bijective (χ.comp N.subtype))
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) (k : ℕ) :
    Nat.card {K : RelativeRank H (p ^ (k + 1)) // ¬ K.val ≤ χ.ker} ≤
      Nat.card (RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ (k + 1))) * (p ^ (k + 1) - 1) +
        Nat.card (RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ k)) := by
  classical
  let Source := {K : RelativeRank H (p ^ (k + 1)) // ¬ K.val ≤ χ.ker}
  let Avoid := {K : Source // ¬ N ≤ K.val.val}
  let Contain := {K : Source // N ≤ K.val.val}
  let High := RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ (k + 1))
  let Low := RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ k)
  let fa (K : Avoid) : High :=
    ⟨K.val.val.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.val.val.property.1,
      ((prime_quotient_relIndex hp N hcard K.val.val.property.1 hHN).2 K.property).trans
        K.val.val.property.2⟩
  let fc (K : Contain) : Low :=
    ⟨K.val.val.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.val.val.property.1, by
      have he := ((prime_quotient_relIndex hp N hcard K.val.val.property.1 hHN).1 K.property).trans
        K.val.val.property.2
      exact Nat.eq_of_mul_eq_mul_right hp.pos (he.trans (pow_succ p k))⟩
  have hc : Function.Injective fc := by
    intro K L he
    have hm := congrArg (fun J : Low => J.val) he
    have hr := congrArg (Subgroup.comap (QuotientGroup.mk' N)) hm
    change Subgroup.comap (QuotientGroup.mk' N) (K.val.val.val.map (QuotientGroup.mk' N)) =
      Subgroup.comap (QuotientGroup.mk' N) (L.val.val.val.map (QuotientGroup.mk' N)) at hr
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simpa [sup_eq_right.mpr K.property, sup_eq_right.mpr L.property] using hr
  have ha (J : High) : Nat.card {K // fa K = J} ≤ p ^ (k + 1) - 1 := by
    let T := {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val ∧ Disjoint K N ∧ ¬ K ≤ χ.ker}
    have hd (K : Avoid) : Disjoint K.val.val.val N := by
      have h := Subgroup.card_dvd_of_le (show K.val.val.val ⊓ N ≤ N from inf_le_right)
      rw [hcard] at h
      obtain ho | he := (Nat.dvd_prime hp).mp h
      · exact disjoint_iff.mpr (Subgroup.card_eq_one.mp ho)
      · have hNK : K.val.val.val ⊓ N = N :=
          Subgroup.eq_of_le_of_card_ge inf_le_right (hcard.trans he.symm).le
        exact False.elim (K.property (hNK.symm.le.trans inf_le_left))
    let g (K : {K // fa K = J}) : T :=
      ⟨K.val.val.val.val, K.val.val.val.property.1, congrArg (fun j : High => j.val) K.property,
        hd K.val, K.val.val.property⟩
    have hg : Function.Injective g := fun _ _ he =>
      Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : T => z.val) he))))
    have hh := central_character_active_avoiding_fiber_bound χ H N hH hN hχ J.val
      J.property.1 hp hcard J.property.2
    exact (Nat.card_le_card_of_injective g hg).trans hh
  have he : Nat.card Source = Nat.card Avoid + Nat.card Contain := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun K : Source => ¬ N ≤ K.val.val)), Nat.card_sum]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => not_not))
  rw [he]
  have hcount : Nat.card Avoid ≤ Nat.card High * (p ^ (k + 1) - 1) := by
    let : Fintype High := Fintype.ofFinite _
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv fa), Nat.card_sigma]
    calc
      _ ≤ ∑ _ : High, (p ^ (k + 1) - 1) := Finset.sum_le_sum (fun j _ => ha j)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  exact Nat.add_le_add hcount (Nat.card_le_card_of_injective fc hc)

/-- For the central section detected by the character, the elementary
model with its new coordinate marked dominates every active rank. -/
theorem central_character_active_rank_comparison {G : Type u} {A : Type v}
    [Group G] [Finite G] [Group A] {p b : ℕ} [Fact p.Prime]
    (χ : G →* A) (H N : Subgroup G) [N.Normal]
    (hH : H ≤ χ.ker) (hN : N ≤ Subgroup.center G) (hHN : ¬ N ≤ H)
    (hχ : Function.Bijective (χ.comp N.subtype))
    (hcard : Nat.card N = p) (hi : H.index = p ^ (b + 1)) (k : ℕ) :
    let F := ZMod p
    let V := Fin b → F
    Nat.card {K : RelativeRank H (p ^ k) // ¬ K.val ≤ χ.ker} ≤
      Nat.card {W : Subspaces F (V × F) (p ^ k) // ¬ W.val ≤ (LinearMap.snd F V F).ker} := by
  let hp : p.Prime := Fact.out
  let Q := H.map (QuotientGroup.mk' N)
  have hQ : Q.index = p ^ b := by
    have hh := (prime_quotient_relIndex hp N hcard (show H ≤ ⊤ from le_top) hHN).1
      (show N ≤ ⊤ from le_top)
    rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
      Subgroup.relIndex_top_right, Subgroup.relIndex_top_right, hi, pow_succ] at hh
    exact Nat.eq_of_mul_eq_mul_right hp.pos hh
  cases k with
  | zero =>
    let : IsEmpty {K : RelativeRank H (p ^ 0) // ¬ K.val ≤ χ.ker} := ⟨fun K => by
      have he : K.val.val = H := le_antisymm (Subgroup.relIndex_eq_one.mp K.val.property.2) K.val.property.1
      exact K.property (he.symm ▸ hH)⟩
    rw [show Nat.card {K : RelativeRank H (p ^ 0) // ¬ K.val ≤ χ.ker} = 0 from Nat.card_of_isEmpty]
    exact Nat.zero_le _
  | succ k =>
    exact (central_character_active_successor_rank_upper χ H N hH hN hHN hχ hp hcard k).trans
      ((Nat.add_le_add (Nat.mul_le_mul_right _ (prime_power_rank Q hQ (k + 1)))
        (prime_power_rank Q hQ k)).trans (elementary_active_successor_rank_lower k (Fin b → ZMod p)))

/-- For the central section detected by the character, inactive ranks
embed through the quotient and then into the zero-coordinate subspace. -/
theorem central_character_inactive_rank_comparison {G : Type u} {A : Type v}
    [Group G] [Finite G] [Group A] {p b : ℕ} [Fact p.Prime]
    (χ : G →* A) (H N : Subgroup G) [N.Normal]
    (hHN : ¬ N ≤ H)
    (hχ : Function.Injective (χ.comp N.subtype))
    (hcard : Nat.card N = p) (hi : H.index = p ^ (b + 1)) (k : ℕ) :
    let F := ZMod p
    let V := Fin b → F
    Nat.card {K : RelativeRank H (p ^ k) // K.val ≤ χ.ker} ≤
      Nat.card {W : Subspaces F (V × F) (p ^ k) // W.val ≤ (LinearMap.snd F V F).ker} := by
  let hp : p.Prime := Fact.out
  let Q := H.map (QuotientGroup.mk' N)
  have hQ : Q.index = p ^ b := by
    have hh := (prime_quotient_relIndex hp N hcard (show H ≤ ⊤ from le_top) hHN).1
      (show N ≤ ⊤ from le_top)
    rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
      Subgroup.relIndex_top_right, Subgroup.relIndex_top_right, hi, pow_succ] at hh
    exact Nat.eq_of_mul_eq_mul_right hp.pos hh
  let S := {K : RelativeRank H (p ^ k) // K.val ≤ χ.ker}
  have havoid (K : S) : ¬ N ≤ K.val.val := by
    intro hn
    have htriv : ∀ n : N, n = 1 := fun n => hχ
      ((MonoidHom.mem_ker.mp (K.property (hn n.property))).trans (map_one _).symm)
    let : Unique N := ⟨⟨1⟩, htriv⟩
    exact hp.ne_one (hcard.symm.trans Nat.card_unique)
  let f (K : S) : RelativeRank Q (p ^ k) :=
    ⟨K.val.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.val.property.1,
      ((prime_quotient_relIndex hp N hcard K.val.property.1 hHN).2 (havoid K)).trans K.val.property.2⟩
  have hf : Function.Injective f := by
    intro K K' he
    have hm := congrArg (fun J : RelativeRank Q (p ^ k) => J.val) he
    have hsub (K K' : S) (hm : (f K).val = (f K').val) (x : G) (hx : x ∈ K.val.val) : x ∈ K'.val.val := by
      change K.val.val.map (QuotientGroup.mk' N) = K'.val.val.map (QuotientGroup.mk' N) at hm
      have hy : QuotientGroup.mk' N x ∈ K'.val.val.map (QuotientGroup.mk' N) :=
        hm ▸ (show QuotientGroup.mk' N x ∈ K.val.val.map (QuotientGroup.mk' N) from ⟨x, hx, rfl⟩)
      obtain ⟨y, hy, hxy⟩ := hy
      have hd : y⁻¹ * x ∈ N := by
        apply (QuotientGroup.eq_one_iff _).mp
        change QuotientGroup.mk' N (y⁻¹ * x) = 1
        rw [map_mul, map_inv, hxy, inv_mul_cancel]
      have hχd : χ (y⁻¹ * x) = 1 := by
        rw [map_mul, map_inv, MonoidHom.mem_ker.mp (K'.property hy), MonoidHom.mem_ker.mp (K.property hx)]
        simp
      have hh : y⁻¹ * x = 1 := congrArg Subtype.val
        (hχ (show (χ.comp N.subtype) ⟨y⁻¹ * x, hd⟩ = (χ.comp N.subtype) 1 from
          hχd.trans (map_one _).symm))
      have hxy' : x = y := by
        calc
          x = y * (y⁻¹ * x) := by simp
          _ = y := by rw [hh, mul_one]
      exact hxy'.symm ▸ hy
    exact Subtype.ext (Subtype.ext (le_antisymm (hsub K K' hm) (hsub K' K hm.symm)))
  refine (Nat.card_le_card_of_injective f hf).trans ((prime_power_rank Q hQ k).trans ?_)
  let F := ZMod p
  let V := Fin b → F
  let i := LinearMap.inl F V F
  have hinj : Function.Injective i := fun _ _ h => congrArg Prod.fst h
  let e (W : Subspaces F V (p ^ k)) :
      {W : Subspaces F (V × F) (p ^ k) // W.val ≤ (LinearMap.snd F V F).ker} :=
    ⟨⟨W.val.map i, (Nat.card_congr (Submodule.equivMapOfInjective i hinj W.val).symm.toEquiv).trans W.property⟩,
      by rintro x ⟨v, _, rfl⟩; rfl⟩
  exact Nat.card_le_card_of_injective e (fun _ _ h => Subtype.ext
    (Submodule.map_injective_of_injective hinj (congrArg (fun W => W.val.val) h)))

/-- A prime-order section detected by a prime-order character maps
bijectively to the character group. -/
theorem prime_character_section_bijective {G A : Type*} [Group G] [Group A] [Finite A]
    {p : ℕ} (hp : p.Prime) (χ : G →* A) (N : Subgroup G)
    (hN : Nat.card N = p) (hA : Nat.card A = p) (hχ : ¬ N ≤ χ.ker) :
    Function.Bijective (χ.comp N.subtype) := by
  let f := χ.comp N.subtype
  have hf : ¬ f = 1 := by
    intro ht
    apply hχ
    intro n hn
    exact DFunLike.congr_fun ht ⟨n, hn⟩
  have hd := f.range.card_subgroup_dvd_card
  rw [hA] at hd
  have hr : Nat.card f.range = p := by
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact (hf (MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp h))).elim
    · exact h
  have ht : f.range = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by rw [hr, Subgroup.card_top, hA])
  have hs : Function.Surjective f := MonoidHom.range_eq_top.mp ht
  let : Finite N := Nat.finite_of_card_ne_zero (hN.symm ▸ hp.ne_zero)
  exact (Nat.bijective_iff_surjective_and_card f).mpr ⟨hs, hN.trans hA.symm⟩

set_option maxHeartbeats 1300000 in
/-- For a faithful cyclic action, every positive rank has at most one
projection and it is marked. A coordinate subspace containing the
marked line supplies a match of the same rank. -/
theorem cyclic_faithful_marked_positive_rank {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {p d : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ (d + 1)) (l : ℕ) (c : Bool) :
    let F := ZMod p
    let V := Fin d → F
    Nat.card {K : RelativeRank (⊥ : Subgroup G) (p ^ (l + 1)) //
        (K.val ≤ (⊥ : Subgroup G) ↔ c = true)} ≤
      Nat.card {W : Subspaces F (V × F) (p ^ (l + 1)) //
        (W.val ≤ (LinearMap.snd F V F).ker ↔ c = true)} := by
  let F := ZMod p
  let V := Fin d → F
  let M := (LinearMap.snd F V F).ker
  let S := {K : RelativeRank (⊥ : Subgroup G) (p ^ (l + 1)) //
    (K.val ≤ (⊥ : Subgroup G) ↔ c = true)}
  let T := {W : Subspaces F (V × F) (p ^ (l + 1)) // (W.val ≤ M ↔ c = true)}
  change Nat.card S ≤ Nat.card T
  have hp : p.Prime := Fact.out
  have hcard (K : S) : Nat.card K.val.val = p ^ (l + 1) :=
    (Subgroup.relIndex_bot_left K.val.val).symm.trans K.val.property.2
  let : CommGroup G := IsCyclic.commGroup
  let : Subsingleton S := ⟨fun X Y =>
    Subtype.ext (Subtype.ext (cyclic_subgroup_card_injective ((hcard X).trans (hcard Y).symm)))⟩
  classical
  by_cases hs : Nonempty S
  swap
  · have : IsEmpty S := not_nonempty_iff.mp hs
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  obtain ⟨X⟩ := hs
  have hmark : ¬ X.val.val ≤ ⊥ := by
    intro h
    have hh := hcard X
    rw [bot_unique h, Subgroup.card_bot] at hh
    exact (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero l)).ne hh
  have hc : c = false := by
    cases c
    · rfl
    · exact (hmark (X.property.mpr rfl)).elim
  have hl : l ≤ d := by
    have hh := Nat.le_of_dvd Nat.card_pos X.val.val.card_subgroup_dvd_card
    rw [hcard X, hG] at hh
    exact Nat.le_of_succ_le_succ ((pow_le_pow_iff_right₀ hp.one_lt).mp hh)
  let a : (Fin l → F) × F →ₗ[F] V × F :=
    { toFun := fun x => (fun i => if hi : i.val < l then x.1 ⟨i.val, hi⟩ else 0, x.2)
      map_add' := by
        intro x y
        apply Prod.ext
        · funext i
          change (if hi : i.val < l then x.1 ⟨i.val, hi⟩ + y.1 ⟨i.val, hi⟩ else 0) =
            (if hi : i.val < l then x.1 ⟨i.val, hi⟩ else 0) +
              (if hi : i.val < l then y.1 ⟨i.val, hi⟩ else 0)
          by_cases hi : i.val < l <;> simp [hi]
        · rfl
      map_smul' := by
        intro r x
        apply Prod.ext
        · funext i
          change (if hi : i.val < l then r * x.1 ⟨i.val, hi⟩ else 0) =
            r * (if hi : i.val < l then x.1 ⟨i.val, hi⟩ else 0)
          by_cases hi : i.val < l <;> simp [hi]
        · rfl }
  have ha : Function.Injective a := by
    intro x y h
    apply Prod.ext
    · funext j
      have hh := congrFun (congrArg Prod.fst h) (Fin.castLE hl j)
      change (if hj : j.val < l then x.1 ⟨j.val, hj⟩ else 0) =
        (if hj : j.val < l then y.1 ⟨j.val, hj⟩ else 0) at hh
      simpa only [dif_pos j.isLt, Fin.eta] using hh
    · exact congrArg (fun z : V × F => z.2) h
  have hA : Nat.card a.range = p ^ (l + 1) := by
    rw [← Nat.card_congr (LinearEquiv.ofInjective a ha).toEquiv, Nat.card_prod, Nat.card_fun,
      Nat.card_fin, Nat.card_eq_fintype_card (α := F), ZMod.card, pow_succ]
  have hAm : ¬ a.range ≤ M := by
    intro h
    have hh := h (show a (0, 1) ∈ a.range from ⟨(0, 1), rfl⟩)
    exact one_ne_zero (show (1 : F) = 0 from hh)
  let W : T := ⟨⟨a.range, hA⟩, by rw [hc]; exact iff_of_false hAm Bool.noConfusion⟩
  exact Nat.card_le_card_of_injective (fun _ : S => W) (fun _ _ _ => Subsingleton.elim _ _)

set_option maxHeartbeats 1800000 in
/-- Each rank of a prime-power interval with a surjective nontrivial cyclic character
embeds by cardinality into the corresponding elementary character class. -/
theorem pgroup_cyclic_character_marked_rank {G : Type u} {A : Type v}
    [Group G] [Finite G] [Group A] [IsCyclic A] [Nontrivial A] {p b : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (χ : G →* A) (hχ : Function.Surjective χ)
    (H : Subgroup G) (hH : H ≤ χ.ker)
    (hi : H.index = p ^ (b + 1)) (k : ℕ) (c : Bool) :
    let F := ZMod p
    let V := Fin b → F
    Nat.card {K : RelativeRank H (p ^ k) // (K.val ≤ χ.ker ↔ c = true)} ≤
      Nat.card {W : Subspaces F (V × F) (p ^ k) // (W.val ≤ (LinearMap.snd F V F).ker ↔ c = true)} := by
  let F := ZMod p
  let hp : p.Prime := Fact.out
  suffices aux : ∀ s : ℕ, ∀ {U : Type u} [Group U] [Finite U],
      Nat.card U = s → IsPGroup p U → ∀ (φ : U →* A), Function.Surjective φ →
      ∀ (B : Subgroup U), B ≤ φ.ker → ∀ d : ℕ, B.index = p ^ (d + 1) →
      ∀ l : ℕ, ∀ m : Bool,
      Nat.card {K : RelativeRank B (p ^ l) // (K.val ≤ φ.ker ↔ m = true)} ≤
        Nat.card {W : Subspaces F ((Fin d → F) × F) (p ^ l) //
          (W.val ≤ (LinearMap.snd F (Fin d → F) F).ker ↔ m = true)} by
    exact aux (Nat.card G) rfl hG χ hχ H hH b hi k c
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro U _ _ hsize hU φ hφ B hB d hidx l m
    cases l with
    | zero =>
      have hzero (K : RelativeRank B (p ^ 0)) : K.val = B :=
        le_antisymm (Subgroup.relIndex_eq_one.mp K.property.2) K.property.1
      cases m with
      | false =>
        let : IsEmpty {K : RelativeRank B (p ^ 0) // (K.val ≤ φ.ker ↔ false = true)} :=
          ⟨fun K => by
            have hKB : K.val.val ≤ φ.ker := by rw [hzero K.val]; exact hB
            exact Bool.noConfusion (K.property.mp hKB)⟩
        rw [show Nat.card {K : RelativeRank B (p ^ 0) // (K.val ≤ φ.ker ↔ false = true)} = 0
          from Nat.card_of_isEmpty]
        exact Nat.zero_le _
      | true =>
        let W : Subspaces F ((Fin d → F) × F) (p ^ 0) := ⟨⊥, Nat.card_unique⟩
        let z : {W : Subspaces F ((Fin d → F) × F) (p ^ 0) //
            (W.val ≤ (LinearMap.snd F (Fin d → F) F).ker ↔ true = true)} :=
          ⟨W, iff_of_true bot_le rfl⟩
        exact Nat.card_le_card_of_injective (fun _ => z) fun X Y _ =>
          Subtype.ext (Subtype.ext ((hzero X.val).trans (hzero Y.val).symm))
    | succ l =>
      by_cases hker : φ.ker = ⊥
      · let : IsCyclic U := isCyclic_of_injective φ (φ.ker_eq_bot_iff.mp hker)
        have hBot : B = ⊥ := bot_unique (hker ▸ hB)
        have hcard : Nat.card U = p ^ (d + 1) := by
          rw [hBot, Subgroup.index_bot] at hidx
          exact hidx
        rw [hBot, hker]
        exact cyclic_faithful_marked_positive_rank hcard l m
      · obtain ⟨N, hNφ, hN, hpN⟩ := exists_central_prime_layer_le_normal hU φ.ker hker
        let : N.Normal := ⟨fun x hx y => by
          have hc := (Subgroup.mem_center_iff.mp (hN hx)) y
          simpa [hc, mul_assoc] using hx⟩
        let ψ := QuotientGroup.lift N φ hNφ
        let Q := B.map (QuotientGroup.mk' N)
        have hψ : Function.Surjective ψ := by
          intro y
          obtain ⟨x, rfl⟩ := hφ y
          exact ⟨QuotientGroup.mk x, rfl⟩
        have hQ : Q ≤ ψ.ker := (character_quotient_mark_iff φ N B hNφ).mpr hB
        have hsmall : Nat.card (U ⧸ N) < s := by
          have he := N.card_mul_index
          change Nat.card N * Nat.card (U ⧸ N) = Nat.card U at he
          rw [hpN, hsize] at he
          have hc : 0 < Nat.card (U ⧸ N) := Nat.card_pos
          nlinarith [hp.one_lt]
        have hrec (e : ℕ) (he : Q.index = p ^ (e + 1)) (r : ℕ) :=
          ih (Nat.card (U ⧸ N)) hsmall rfl (hU.to_quotient N) ψ hψ Q hQ e he r m
        let M (J : Subgroup (U ⧸ N)) : Prop := (J ≤ ψ.ker ↔ m = true)
        have hm (r : ℕ) : Nat.card {K : RelativeRank B r // (K.val ≤ φ.ker ↔ m = true)} =
            Nat.card {K : RelativeRank B r // M (K.val.map (QuotientGroup.mk' N))} :=
          Nat.card_congr (Equiv.subtypeEquivRight (fun K =>
            iff_congr (character_quotient_mark_iff φ N K.val hNφ).symm Iff.rfl))
        rw [hm]
        by_cases hNB : N ≤ B
        · have hv : Q.index = p ^ (d + 1) :=
            (B.index_map_eq (QuotientGroup.mk'_surjective N) (by simpa using hNB)).trans hidx
          exact (relative_rank_quotient_le_where B N hNB _ M).trans (hrec d hv (l + 1))
        · have hv : Q.index = p ^ d := by
            have hh := (prime_quotient_relIndex hp N hpN (show B ≤ ⊤ from le_top) hNB).1
              (show N ≤ ⊤ from le_top)
            rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
              Subgroup.relIndex_top_right, Subgroup.relIndex_top_right, hidx, pow_succ] at hh
            exact Nat.eq_of_mul_eq_mul_right hp.pos hh
          cases d with
          | zero =>
            have ht : Q = ⊤ := Subgroup.index_eq_one.mp (by simpa using hv)
            obtain ⟨y, hy⟩ := exists_ne (1 : A)
            obtain ⟨x, hx⟩ := hψ y
            have he := MonoidHom.mem_ker.mp (hQ (ht.symm ▸ Subgroup.mem_top x))
            exact (hy (hx.symm.trans he)).elim
          | succ d =>
            exact (central_successor_rank_upper_where B N hN hNB hp hpN l M).trans
              ((Nat.add_le_add (Nat.mul_le_mul_right _ (hrec d hv (l + 1))) (hrec d hv l)).trans
                (elementary_marked_successor_rank_lower d l m))

theorem pgroup_prime_character_marked_rank {G : Type u} {A : Type v}
    [Group G] [Finite G] [Group A] [Finite A] {p b : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (χ : G →* A) (hχ : Function.Surjective χ)
    (hA : Nat.card A = p) (H : Subgroup G) (hH : H ≤ χ.ker)
    (hi : H.index = p ^ (b + 1)) (k : ℕ) (c : Bool) :
    let F := ZMod p
    let V := Fin b → F
    Nat.card {K : RelativeRank H (p ^ k) // (K.val ≤ χ.ker ↔ c = true)} ≤
      Nat.card {W : Subspaces F (V × F) (p ^ k) // (W.val ≤ (LinearMap.snd F V F).ker ↔ c = true)} := by
  let : Nontrivial A := by
    by_contra hn
    let : Subsingleton A := not_nontrivial_iff_subsingleton.mp hn
    exact (Fact.out : p.Prime).ne_one (hA.symm.trans Nat.card_unique)
  let : IsCyclic A := isCyclic_of_prime_card hA
  exact pgroup_cyclic_character_marked_rank hG χ hχ H hH hi k c

set_option maxHeartbeats 1300000 in
/-- The marked rank comparison yields one injection of projection subgroups
that preserves relative order and containment in the character kernel. -/
theorem cyclic_character_projection_embedding {G : Type u} {A : Type v}
    [Group G] [Finite G] [Group A] [IsCyclic A] [Nontrivial A] {p b : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (χ : G →* A) (hχ : Function.Surjective χ)
    (H : Subgroup G) (hH : H ≤ χ.ker)
    (hi : H.index = p ^ (b + 1)) :
    let F := ZMod p
    let V := (Fin b → F) × F
    ∃ e : {K : Subgroup G // H ≤ K} ↪ Submodule F V,
      ∀ K, Nat.card (e K) = H.relIndex K.val ∧
        ((e K ≤ (LinearMap.snd F (Fin b → F) F).ker) ↔ K.val ≤ χ.ker) := by
  classical
  let F := ZMod p
  let V := (Fin b → F) × F
  let M := (LinearMap.snd F (Fin b → F) F).ker
  let S (r : ℕ × Bool) := {K : RelativeRank H (p ^ r.1) // (K.val ≤ χ.ker ↔ r.2 = true)}
  let T (r : ℕ × Bool) := {K : Subspaces F V (p ^ r.1) // (K.val ≤ M ↔ r.2 = true)}
  have hex (r : ℕ × Bool) : Nonempty (S r ↪ T r) := by
    let : Fintype (S r) := Fintype.ofFinite _
    let : Fintype (T r) := Fintype.ofFinite _
    apply Function.Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact pgroup_cyclic_character_marked_rank hG χ hχ H hH hi r.1 r.2
  let f (r : ℕ × Bool) := (hex r).some
  let I := {K : Subgroup G // H ≤ K}
  have hr (K : I) : ∃ k, H.relIndex K.val = p ^ k := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
      (hi ▸ Subgroup.relIndex_dvd_index_of_le K.property)
    exact ⟨k, hk⟩
  let tag (K : I) : Σ r, S r :=
    ⟨((hr K).choose, decide (K.val ≤ χ.ker)),
      ⟨⟨K.val, K.property, (hr K).choose_spec⟩, (Bool.decide_iff _).symm⟩⟩
  let e (K : I) : Submodule F V := (f (tag K).1 (tag K).2).val.val
  have he (K : I) : Nat.card (e K) = H.relIndex K.val :=
    (f (tag K).1 (tag K).2).val.property.trans (hr K).choose_spec.symm
  have hm (K : I) : (e K ≤ M ↔ K.val ≤ χ.ker) :=
    (f (tag K).1 (tag K).2).property.trans (Bool.decide_iff _)
  refine ⟨⟨e, ?_⟩, fun K => ⟨he K, hm K⟩⟩
  intro K L hh
  have hK : H.relIndex K.val = H.relIndex L.val :=
    (he K).symm.trans ((congrArg (fun U : Submodule F V => Nat.card U) hh).trans (he L))
  have hk : (tag K).1.1 = (tag L).1.1 :=
    (Nat.pow_right_injective (Fact.out : p.Prime).one_lt)
      ((hr K).choose_spec.symm.trans (hK.trans (hr L).choose_spec))
  have hb : (tag K).1.2 = (tag L).1.2 := by
    change decide (K.val ≤ χ.ker) = decide (L.val ≤ χ.ker)
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact (hm K).symm.trans (hh.symm ▸ hm L)
  have ht : (tag K).1 = (tag L).1 := Prod.ext hk hb
  have hsame (r s : ℕ × Bool) (x : S r) (y : S s) (h : r = s)
      (hm : (f r x).val.val = (f s y).val.val) : x.val.val = y.val.val := by
    subst s
    exact congrArg (fun z : S r => z.val.val) ((f r).injective (Subtype.ext (Subtype.ext hm)))
  exact Subtype.ext (hsame (tag K).1 (tag L).1 (tag K).2 (tag L).2 ht hh)

theorem prime_character_projection_embedding {G : Type u} {A : Type v}
    [Group G] [Finite G] [Group A] [Finite A] {p b : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (χ : G →* A) (hχ : Function.Surjective χ)
    (hA : Nat.card A = p) (H : Subgroup G) (hH : H ≤ χ.ker)
    (hi : H.index = p ^ (b + 1)) :
    let F := ZMod p
    let V := (Fin b → F) × F
    ∃ e : {K : Subgroup G // H ≤ K} ↪ Submodule F V,
      ∀ K, Nat.card (e K) = H.relIndex K.val ∧
        ((e K ≤ (LinearMap.snd F (Fin b → F) F).ker) ↔ K.val ≤ χ.ker) := by
  let : Nontrivial A := by
    by_contra hn
    let : Subsingleton A := not_nontrivial_iff_subsingleton.mp hn
    exact (Fact.out : p.Prime).ne_one (hA.symm.trans Nat.card_unique)
  let : IsCyclic A := isCyclic_of_prime_card hA
  exact cyclic_character_projection_embedding hG χ hχ H hH hi

/-- A quotient action is trivial if every action difference lies in
the subspace being factored out. -/
theorem quotient_action_eq_one_iff_sub_mem {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) (L : Submodule F V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) :
    quotientModuleAction ρ L hL = 1 ↔ ∀ g v, ρ g v - v ∈ L := by
  constructor
  · intro h g v
    rw [← Submodule.ker_mkQ L]
    apply LinearMap.mem_ker.mpr
    rw [map_sub, ← quotientModuleAction_mkQ ρ L hL g v, h]
    exact sub_self _
  · intro h
    ext g x
    obtain ⟨v, rfl⟩ := L.mkQ_surjective x
    have hx : ρ g v - v ∈ L.mkQ.ker := by rw [Submodule.ker_mkQ]; exact h g v
    have hz : L.mkQ (ρ g v - v) = 0 := LinearMap.mem_ker.mp hx
    rwa [map_sub, sub_eq_zero, ← quotientModuleAction_mkQ ρ L hL g v] at hz

/-- With globally invariant bottom intersection, saturation has no
effect on which projected actions are trivial. -/
theorem saturatedProjectionAction_eq_one_iff_of_invariant {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) (L : Submodule F V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (J : Subgroup G) :
    saturatedProjectionAction ρ L J = 1 ↔ (quotientModuleAction ρ L hL).comp J.subtype = 1 := by
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let hJ : ∀ g : J, ∀ v ∈ L, σ g v ∈ L := fun g => hL g.val
  have he : M = L := le_antisymm (invariantSpan_le σ le_rfl hJ) (le_invariantSpan σ L)
  change quotientModuleAction σ M (invariantSpan_invariant σ L) = 1 ↔ quotientModuleAction σ L hJ = 1
  exact (quotient_action_eq_one_iff_sub_mem σ M _).trans
    ((show (∀ g v, σ g v - v ∈ M) ↔ ∀ g v, σ g v - v ∈ L by rw [he]).trans
      (quotient_action_eq_one_iff_sub_mem σ L hJ).symm)

set_option maxHeartbeats 1300000 in
/-- Below twice the moving-block dimension, an equivariant map with
smaller kernel detects triviality of a prime-power action. -/
theorem action_eq_one_iff_of_small_equivariant_kernel {G V W : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] [AddCommGroup W]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (σ : G →* W ≃ₗ[ZMod p] W)
    (f : V →ₗ[ZMod p] W) (hf : Function.Surjective f)
    (he : ∀ g v, f (ρ g v) = σ g (f v))
    (hd : Module.finrank (ZMod p) V < 2 * orderOf (p : ZMod q))
    (hk : Module.finrank (ZMod p) f.ker < orderOf (p : ZMod q)) :
    ρ = 1 ↔ σ = 1 := by
  let F := ZMod p
  let : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc (⊤ : Subgroup G)
  constructor
  · intro ht
    ext g w
    obtain ⟨v, rfl⟩ := hf w
    rw [← he, ht]
    rfl
  · intro ht
    by_contra hn
    let T := subgroup_average (⊤ : Subgroup G) ρ
    have hT : T.ker ≤ f.ker := by
      intro v hv
      have hfix (g : G) : f (ρ g v) = f v := by rw [he, ht]; rfl
      have hmap : f (T v) = f v := by
        rw [show T v = _ from subgroup_average_apply ⊤ ρ v, map_smul, map_sum]
        simp only [hfix, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F,
          smul_smul, inv_mul_cancel₀ hr, one_smul]
      change T v = 0 at hv
      rw [hv, map_zero] at hmap
      exact LinearMap.mem_ker.mpr hmap.symm
    have hw := finrank_averaging_kernel_eq_order_of_lt_two_order hG ρ hr hd hn
    exact (not_le_of_gt hk) (hw ▸ Submodule.finrank_mono hT)

set_option maxHeartbeats 1300000 in
/-- An active globally saturated action leaves too little extra
saturation to hide an active local projection. -/
theorem saturatedProjectionAction_eq_one_iff_of_global_active {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hact : quotientModuleAction ρ (invariantSpan ρ L) (invariantSpan_invariant ρ L) ≠ 1)
    (J : Subgroup G) :
    saturatedProjectionAction ρ L J = 1 ↔
      (quotientModuleAction ρ (invariantSpan ρ L) (invariantSpan_invariant ρ L)).comp J.subtype = 1 := by
  let F := ZMod p
  let N := invariantSpan ρ L
  let τ := quotientModuleAction ρ N (invariantSpan_invariant ρ L)
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let hM := invariantSpan_invariant σ L
  let α := saturatedProjectionAction ρ L J
  let β := τ.comp J.subtype
  have hMN : M ≤ N := invariantSpan_le σ (le_invariantSpan ρ L)
    (fun g => invariantSpan_invariant ρ L g.val)
  have hLM : L ≤ M := le_invariantSpan σ L
  let f := M.mapQ N LinearMap.id hMN
  have hf : Function.Surjective f := by
    intro w
    obtain ⟨v, rfl⟩ := N.mkQ_surjective w
    exact ⟨M.mkQ v, rfl⟩
  have hcomm (g : J) (v : V ⧸ M) : f (α g v) = β g (f v) := by
    obtain ⟨x, rfl⟩ := M.mkQ_surjective v
    rfl
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ N) := Finite.of_surjective N.mkQ N.mkQ_surjective
  let : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc (⊤ : Subgroup G)
  have hdN := (finrank_quotient_le_of_le (hLM.trans hMN)).trans_lt hd
  have hw := finrank_averaging_kernel_eq_order_of_lt_two_order hG τ hr hdN hact
  have hdim : orderOf (p : ZMod q) ≤ Module.finrank F (V ⧸ N) :=
    hw ▸ Submodule.finrank_le _
  have hsum := (N.map L.mkQ).finrank_quotient_add_finrank
  rw [(Submodule.quotientQuotientEquivQuotient L N (hLM.trans hMN)).finrank_eq] at hsum
  have hsmall : Module.finrank F (N.map L.mkQ) < orderOf (p : ZMod q) := by
    dsimp [F] at hdim hsum ⊢
    omega
  have hk : Module.finrank F f.ker < orderOf (p : ZMod q) := by
    change Module.finrank F (M.mapQ N LinearMap.id hMN).ker < _
    rw [Submodule.ker_mapQ, Submodule.comap_id]
    have hn := finrank_map_mkQ_add M N hMN
    have hn' := finrank_map_mkQ_add L N (hLM.trans hMN)
    have hl := Submodule.finrank_mono hLM
    dsimp [F] at hn hn' hl hsmall ⊢
    omega
  exact action_eq_one_iff_of_small_equivariant_kernel (hG.to_subgroup J) hc α β f hf hcomm
    ((finrank_quotient_le_of_le hLM).trans_lt hd) hk

set_option maxHeartbeats 1300000 in
/-- If the projected bottom still acts after global saturation, it sees
the whole local image in the first active degree range, so all fibers
have multiplicity one. No invariance of the original intersection is needed. -/
theorem split_prime_power_comparison_of_globally_saturated_active_bottom {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p q a : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hG : IsPGroup q G) (hi : Y.index = q ^ a) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (hY : (quotientModuleAction ρ (invariantSpan ρ L) (invariantSpan_invariant ρ L)).comp Y.subtype ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let F := ZMod p
  let N := invariantSpan ρ L
  let β := quotientModuleAction ρ N (invariantSpan_invariant ρ L)
  let Q := Multiplicative (Fin a → ZMod q)
  have hQ : Nat.card Q = Y.index := by
    change Nat.card (Fin a → ZMod q) = Y.index
    rw [hi, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card]
  obtain ⟨e, he⟩ := prime_power_interval_rank_embedding Y hi
  refine split_interval_embedding_of_sections Y ρ L hL hQ e he ?_
  refine split_interval_sections_of_multiplicity_one Y ρ L hL
    (relIndex_cast_ne_zero_of_coprime_prime_power Y hi hc) ?_
  intro z
  rw [splitCoordinateMultiplicity_eq_if_of_lt_two_order hG hc Y ρ L hd (Or.inr hval) z]
  split
  · rename_i h
    exfalso
    apply h.2
    let J := z.val.1
    let Y' := Y.subgroupOf J
    let D := z.val.2
    let σ := ρ.comp J.subtype
    let M := invariantSpan σ L
    let α := saturatedProjectionAction ρ L J
    let θ := quotientModuleAction σ D (fun g => z.property.2.2 g.val g.property)
    have hMN : M ≤ N := invariantSpan_le σ (le_invariantSpan ρ L)
      (fun g => invariantSpan_invariant ρ L g.val)
    have hMD : M ≤ D := invariantSpan_le σ z.property.2.1 (fun g => z.property.2.2 g.val g.property)
    have hY' : α.comp Y'.subtype ≠ 1 := by
      intro ht
      apply hY
      have hh := (quotient_action_eq_one_iff_sub_mem (σ.comp Y'.subtype) M
        (fun g => invariantSpan_invariant σ L g.val)).mp ht
      exact (quotient_action_eq_one_iff_sub_mem (ρ.comp Y.subtype) N
        (fun g => invariantSpan_invariant ρ L g.val)).mpr
        (fun g v => hMN (hh ⟨⟨g.val, z.property.1 g.property⟩, g.property⟩ v))
    let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
    have hcα : Nat.card α.range = q := by
      have hdeg := (finrank_quotient_le_of_le (le_invariantSpan σ L)).trans_lt hd
      rcases pgroup_linear_action_card_eq_one_or_prime_of_lt_two_order (hG.to_subgroup J) hc hdeg hval α with h | h
      · have ht := MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp h)
        exact (hY' (by rw [ht]; rfl)).elim
      · exact h
    have hr := range_restrict_eq_of_nontrivial_prime_image α hcα Y' hY'
    change θ = 1
    ext g x
    obtain ⟨v, rfl⟩ := D.mkQ_surjective x
    have hg : α g ∈ (α.comp Y'.subtype).range :=
      hr.symm ▸ (show α g ∈ α.range from ⟨g, rfl⟩)
    obtain ⟨y, hy⟩ := hg
    have hbot : Y'.map θ = ⊥ := h.1
    have hyθ : θ y.val = 1 := Subgroup.mem_bot.mp
      (hbot ▸ (show θ y.val ∈ Y'.map θ from ⟨y.val, y.property, rfl⟩))
    have hv : M.mkQ (ρ y.val.val v) = M.mkQ (ρ g.val v) := DFunLike.congr_fun hy (M.mkQ v)
    let f := M.mapQ D LinearMap.id hMD
    have hf : θ y.val (D.mkQ v) = θ g (D.mkQ v) := congrArg f hv
    rw [hyθ] at hf
    exact hf.symm
  · rfl

set_option maxHeartbeats 1800000 in
/-- When global saturation leaves an active action but the bottom acts
trivially after saturation, the global character controls the comparison. -/
theorem split_prime_power_comparison_of_globally_saturated_trivial_bottom {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p q a : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hG : IsPGroup q G) (hi : Y.index = q ^ a) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : Module.finrank (ZMod p) (V ⧸ L) ≤ orderOf (p : ZMod q) ∨
      ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (hact : quotientModuleAction ρ (invariantSpan ρ L) (invariantSpan_invariant ρ L) ≠ 1)
    (hY : (quotientModuleAction ρ (invariantSpan ρ L) (invariantSpan_invariant ρ L)).comp Y.subtype = 1) :
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K // B ≤ K} ↪ Subgroup D, ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let F := ZMod p
  let N := invariantSpan ρ L
  let Q := V ⧸ N
  let P := Fin (Module.finrank F (V ⧸ L) - Module.finrank F Q) → F
  let W := Q × P
  let B := splitCoordinateSubgroup Y ρ L hL
  let τ := quotientModuleAction ρ N (invariantSpan_invariant ρ L)
  let : Finite Q := Finite.of_surjective N.mkQ N.mkQ_surjective
  have hn := finrank_quotient_le_of_le (le_invariantSpan ρ L)
  have hw : Module.finrank F (V ⧸ L) = Module.finrank F W :=
    (finrank_with_trivial_padding hn).symm
  have ha : a ≠ 0 := by
    intro he
    have htop : Y = ⊤ := Subgroup.index_eq_one.mp (by simpa only [he, pow_zero] using hi)
    apply hact
    ext g v
    have hh := DFunLike.congr_fun hY (⟨g, htop.symm ▸ Subgroup.mem_top g⟩ : Y)
    exact DFunLike.congr_fun hh v
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  let : Finite τ.range := Finite.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  let : Nontrivial τ.range := by
    by_contra! h
    apply hact
    apply MonoidHom.ext
    intro g
    exact congrArg Subtype.val (Subsingleton.elim (τ.rangeRestrict g) 1)
  let : IsCyclic τ.range := by
    rcases hval with h | h
    · have hq : Module.finrank F Q = orderOf (p : ZMod q) := by
        apply le_antisymm (hn.trans h)
        by_contra! hs
        exact hact (pgroup_linear_action_eq_one_of_small_degree hG hc
          (prime_not_dvd_pow_sub_one_of_lt_order hs) τ)
      exact isCyclic_linear_action_range_at_exact_degree hG hc hq τ
    · rcases pgroup_linear_action_card_eq_one_or_prime_of_lt_two_order hG hc (hn.trans_lt hd) h τ with h | h
      · exact (hact (MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp h))).elim
      · exact isCyclic_of_prime_card h
  obtain ⟨ψ, hψ⟩ := exists_prime_subaction hG τ hact
  let χ := τ.rangeRestrict
  have hYχ : Y ≤ χ.ker := by
    intro y hy
    apply Subtype.ext
    exact DFunLike.congr_fun hY (⟨y, hy⟩ : Y)
  obtain ⟨e, he⟩ := cyclic_character_projection_embedding hG χ τ.rangeRestrict_surjective Y hYχ hi
  let T := (Fin b → ZMod q) × ZMod q
  let U := Multiplicative T
  let c : Submodule (ZMod q) T ≃ Subgroup U :=
    (AddSubgroup.toZModSubmodule q).symm.toEquiv.trans AddSubgroup.toSubgroup.toEquiv
  let π := e.trans c.toEmbedding
  let pr : U →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let σ := actionWithTrivialFactor (P := P) (ψ.comp pr)
  have hmark (J : {J : Subgroup G // Y ≤ J}) :
      σ.comp (π J).subtype = 1 ↔ saturatedProjectionAction ρ L J.val = 1 := by
    rw [saturatedProjectionAction_eq_one_iff_of_global_active hG hc ρ L hd hact J.val]
    -- The source character and the model action detect the same marked projections.
    constructor
    · intro hs
      ext g v
      have hker : J.val ≤ χ.ker := (he J).2.mp (by
        intro x hx
        have hxs : Multiplicative.ofAdd x ∈ π J := hx
        have hh := DFunLike.congr_fun hs (⟨Multiplicative.ofAdd x, hxs⟩ : π J)
        have hψeq : ψ (pr (Multiplicative.ofAdd x)) = 1 := by
          ext v
          exact congrArg Prod.fst (DFunLike.congr_fun hh (v, (0 : P)))
        have hpr : pr (Multiplicative.ofAdd x) = 1 := hψ (hψeq.trans (map_one ψ).symm)
        exact LinearMap.mem_ker.mpr (show x.2 = 0 from hpr))
      have hg := congrArg Subtype.val (MonoidHom.mem_ker.mp (hker g.property))
      exact DFunLike.congr_fun hg v
    · intro hs
      have hker : J.val ≤ χ.ker := by
        intro g hg
        apply Subtype.ext
        exact DFunLike.congr_fun hs (⟨g, hg⟩ : J.val)
      have hm := (he J).2.mpr hker
      ext x v
      have hx : Multiplicative.toAdd x.val ∈ e J := x.property
      have hpr : pr x.val = 1 := LinearMap.mem_ker.mp (hm hx)
      · change ψ (pr x.val) v.1 = v.1
        rw [hpr, map_one]
        rfl
      · rfl
  have hcard : Nat.card U = q ^ (b + 1) := by
    change Nat.card ((Fin b → ZMod q) × ZMod q) = _
    have hq' : Nat.card (ZMod q) = q := by simp [Nat.card_eq_fintype_card, ZMod.card]
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, hq', pow_succ]
  have hU : IsPGroup q U := IsPGroup.iff_card.mpr ⟨b + 1, hcard⟩
  obtain ⟨f, hf⟩ := split_interval_embedding_of_matching_projection_actions hG hU hc Y ρ σ L hL hi hcard hd hw hval π (fun J => (he J).1)
    (fun J _ hJ hs => hJ ((hmark J).mp hs))
    (fun J hJ hs => (hJ ((hmark J).mpr hs)).elim)
  let D := Multiplicative W ⋊[linearActionMulAut σ] U
  refine ⟨D, inferInstance, ?_, f, hf⟩
  let : Fintype W := Fintype.ofFinite _
  have hW : Nat.card W = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card, ← hw]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F] at hh ⊢
    omega
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hcard,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, hi]
  have htop : splitKernelIntersection ρ (⊤ : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  rw [htop, finrank_top]
  exact congrArg (· * q ^ (b + 1)) hW

/-- If the globally saturated action is active, the comparison works
with any bottom intersection in the first active degree range. -/
theorem split_prime_power_comparison_of_global_active {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p q a : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hG : IsPGroup q G) (hi : Y.index = q ^ a) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (hact : quotientModuleAction ρ (invariantSpan ρ L) (invariantSpan_invariant ρ L) ≠ 1) :
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K // B ≤ K} ↪ Subgroup D, ∀ K, Nat.card (e K) = B.relIndex K.val := by
  classical
  by_cases h : (quotientModuleAction ρ (invariantSpan ρ L) (invariantSpan_invariant ρ L)).comp Y.subtype = 1
  · exact split_prime_power_comparison_of_globally_saturated_trivial_bottom Y ρ L hL hG hi hc hd (Or.inr hval) hact h
  · obtain ⟨hcard, e, he⟩ :=
      split_prime_power_comparison_of_globally_saturated_active_bottom Y ρ L hL hG hi hc hd hval h
    exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance, hcard, e, he⟩

/-- Transfer the globally active saturation comparison through Sylow restriction. -/
theorem coprime_prime_power_comparison_of_global_active {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (P : Sylow q G)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (hact :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      quotientModuleAction ρ (invariantSpan ρ L) (invariantSpan_invariant ρ L) ≠ 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  obtain ⟨hL, hidx, e, he⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, f, hf⟩ :=
    split_prime_power_comparison_of_global_active Y ρ L hL P.isPGroup' hy hc hd hval hact
  exact ⟨D, inferInstance, hcard.trans hidx, e.trans f, fun K => (hf (e K)).trans (he K)⟩

set_option maxHeartbeats 1800000 in
/-- If the invariant bottom intersection has trivial bottom action,
the prime-character mark determines the comparison even for a nonnormal bottom. -/
theorem split_prime_power_comparison_of_invariant_trivial_bottom {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p q a : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hG : IsPGroup q G) (hi : Y.index = q ^ a) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype = 1) :
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K // B ≤ K} ↪ Subgroup D, ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let M := invariantSpan ρ L
  let β := quotientModuleAction ρ M (invariantSpan_invariant ρ L)
  let τ := quotientModuleAction ρ L hL
  have he : M = L := le_antisymm (invariantSpan_le ρ le_rfl hL) (le_invariantSpan ρ L)
  have heq {U : Type u} [Group U] (f : U →* G) : β.comp f = 1 ↔ τ.comp f = 1 := by
    let σ := ρ.comp f
    let hM : ∀ g, ∀ v ∈ M, σ g v ∈ M := fun g => invariantSpan_invariant ρ L (f g)
    let hL' : ∀ g, ∀ v ∈ L, σ g v ∈ L := fun g => hL (f g)
    have hb : β.comp f = quotientModuleAction σ M hM := by
      ext g v
      obtain ⟨x, rfl⟩ := M.mkQ_surjective v
      rfl
    have ht : τ.comp f = quotientModuleAction σ L hL' := by
      ext g v
      obtain ⟨x, rfl⟩ := L.mkQ_surjective v
      rfl
    rw [hb, ht]
    exact (quotient_action_eq_one_iff_sub_mem σ M hM).trans
      ((show (∀ g v, σ g v - v ∈ M) ↔ ∀ g v, σ g v - v ∈ L by rw [he]).trans
        (quotient_action_eq_one_iff_sub_mem σ L hL').symm)
  by_cases hact : β = 1
  · have hs (J : Subgroup G) : saturatedProjectionAction ρ L J = 1 :=
      (saturatedProjectionAction_eq_one_iff_of_invariant ρ L hL J).mpr
        ((heq J.subtype).mp (by rw [hact]; rfl))
    obtain ⟨hcard, e, hf⟩ := split_prime_power_projected_comparison_of_no_active_projection
      Y ρ L (fun g _ => hL g) hG hi hc (fun J _ => hs J)
    exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance, hcard, e, hf⟩
  · exact split_prime_power_comparison_of_globally_saturated_trivial_bottom Y ρ L
      (fun g _ => hL g) hG hi hc hd (Or.inr hval) hact ((heq Y.subtype).mpr hY)

/-- A globally invariant bottom intersection admits the full comparison
in the first active degree range for any prime-power projected interval. -/
theorem split_prime_power_comparison_of_invariant_bottom {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p q a : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hG : IsPGroup q G) (hi : Y.index = q ^ a) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1) :
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K // B ≤ K} ↪ Subgroup D, ∀ K, Nat.card (e K) = B.relIndex K.val := by
  classical
  by_cases h : (quotientModuleAction ρ L hL).comp Y.subtype = 1
  · exact split_prime_power_comparison_of_invariant_trivial_bottom Y ρ L hL hG hi hc hd hval h
  · obtain ⟨hcard, e, he⟩ :=
      split_prime_power_comparison_of_invariant_active_bottom Y ρ L hL hG hi hc hd hval h
    exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance, hcard, e, he⟩

/-- Transfer the invariant-bottom first-active-degree comparison to
the original extension via its canonical Sylow restriction. -/
theorem coprime_prime_power_comparison_of_invariant_bottom {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (P : Sylow q G)
    (hL :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      ∃ e : {K : Subgroup E // B ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = B.relIndex K.val := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  obtain ⟨_, hidx, e, he⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, f, hf⟩ :=
    split_prime_power_comparison_of_invariant_bottom Y ρ L hL P.isPGroup' hy hc hd hval
  exact ⟨D, inferInstance, hcard.trans hidx, e.trans f, fun K => (hf (e K)).trans (he K)⟩

/-- A saturation jump is measured by the difference of the two
dimensions already absorbed from the bottom quotient. -/
theorem finrank_map_mkQ_eq_saturation_difference {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {L M N : Submodule F V} (hLM : L ≤ M) (hMN : M ≤ N) :
    Module.finrank F (N.map M.mkQ) =
      Module.finrank F (N.map L.mkQ) - Module.finrank F (M.map L.mkQ) := by
  have hm := finrank_map_mkQ_add L M hLM
  have hn := finrank_map_mkQ_add L N (hLM.trans hMN)
  have hmn := finrank_map_mkQ_add M N hMN
  omega

set_option maxHeartbeats 1300000 in
/-- At comparable projections, a saturation jump smaller than one
moving block preserves detection of the smaller projection's action. -/
theorem saturatedProjectionAction_eq_one_iff_restrict_of_small_jump {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    {J K : Subgroup G} (hJK : J ≤ K)
    (hj : Module.finrank (ZMod p) ((invariantSpan (ρ.comp K.subtype) L).map L.mkQ) -
        Module.finrank (ZMod p) ((invariantSpan (ρ.comp J.subtype) L).map L.mkQ) <
      orderOf (p : ZMod q)) :
    saturatedProjectionAction ρ L J = 1 ↔
      (saturatedProjectionAction ρ L K).comp (Subgroup.inclusion hJK) = 1 := by
  let F := ZMod p
  let σ := ρ.comp J.subtype
  let σ' := ρ.comp K.subtype
  let M := invariantSpan σ L
  let N := invariantSpan σ' L
  let α := saturatedProjectionAction ρ L J
  let β := (saturatedProjectionAction ρ L K).comp (Subgroup.inclusion hJK)
  have hMN : M ≤ N := invariantSpan_restrict_mono ρ L hJK
  have hLM : L ≤ M := le_invariantSpan σ L
  let f := M.mapQ N LinearMap.id hMN
  have hf : Function.Surjective f := by
    intro w
    obtain ⟨v, rfl⟩ := N.mkQ_surjective w
    exact ⟨M.mkQ v, rfl⟩
  have hcomm (g : J) (v : V ⧸ M) : f (α g v) = β g (f v) := by
    obtain ⟨x, rfl⟩ := M.mkQ_surjective v
    rfl
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  have hk : Module.finrank F f.ker < orderOf (p : ZMod q) := by
    change Module.finrank F (M.mapQ N LinearMap.id hMN).ker < _
    rw [Submodule.ker_mapQ, Submodule.comap_id, finrank_map_mkQ_eq_saturation_difference hLM hMN]
    exact hj
  exact action_eq_one_iff_of_small_equivariant_kernel (hG.to_subgroup J) hc α β f hf hcomm
    ((finrank_quotient_le_of_le hLM).trans_lt hd) hk

/-- An active saturated projection has absorbed fewer than one moving
block from the bottom quotient. -/
theorem finrank_saturation_lt_order_of_active {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (J : Subgroup G) (hact : saturatedProjectionAction ρ L J ≠ 1) :
    Module.finrank (ZMod p) ((invariantSpan (ρ.comp J.subtype) L).map L.mkQ) <
      orderOf (p : ZMod q) := by
  let F := ZMod p
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  have hl : L ≤ M := le_invariantSpan σ L
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hw := finrank_averaging_kernel_eq_order_of_lt_two_order (hG.to_subgroup J) τ hr
    ((finrank_quotient_le_of_le hl).trans_lt hd) hact
  have hdim : orderOf (p : ZMod q) ≤ Module.finrank F (V ⧸ M) :=
    hw ▸ Submodule.finrank_le _
  have hsum := (M.map L.mkQ).finrank_quotient_add_finrank
  rw [(Submodule.quotientQuotientEquivQuotient L M hl).finrank_eq] at hsum
  change Module.finrank F (M.map L.mkQ) < _
  dsimp [F] at hdim hsum ⊢
  omega

/-- Below an active projection, a single prime-order character detects
every active local projection even if the global action is trivial. -/
theorem exists_character_for_projections_below_active {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hval : ¬ q ^ 2 ∣ p ^ orderOf (p : ZMod q) - 1)
    (K : Subgroup G) (hK : saturatedProjectionAction ρ L K ≠ 1) :
    ∃ χ : K →* Multiplicative (ZMod q), Function.Surjective χ ∧
      ∀ J : Subgroup G, J ≤ K →
        (saturatedProjectionAction ρ L J = 1 ↔ J.subgroupOf K ≤ χ.ker) := by
  let M := invariantSpan (ρ.comp K.subtype) L
  let τ := saturatedProjectionAction ρ L K
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  have hcτ : Nat.card τ.range = q := by
    have hg := (finrank_quotient_le_of_le (le_invariantSpan (ρ.comp K.subtype) L)).trans_lt hd
    rcases pgroup_linear_action_card_eq_one_or_prime_of_lt_two_order (hG.to_subgroup K) hc hg hval τ with h | h
    · exact (hK (MonoidHom.range_eq_bot_iff.mp (Subgroup.card_eq_one.mp h))).elim
    · exact h
  have hq : Nat.card (Multiplicative (ZMod q)) = q := by
    change Nat.card (ZMod q) = q
    simp [Nat.card_eq_fintype_card, ZMod.card]
  let e : τ.range ≃* Multiplicative (ZMod q) := mulEquivOfPrimeCardEq hcτ hq
  let χ := e.toMonoidHom.comp τ.rangeRestrict
  have hχ : Function.Surjective χ := e.surjective.comp τ.rangeRestrict_surjective
  have he (g : K) : χ g = 1 ↔ τ g = 1 := by
    change e (τ.rangeRestrict g) = 1 ↔ τ g = 1
    rw [← e.map_one, e.injective.eq_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  refine ⟨χ, hχ, fun J hJK => ?_⟩
  have hj :
      Module.finrank (ZMod p) (M.map L.mkQ) -
          Module.finrank (ZMod p) ((invariantSpan (ρ.comp J.subtype) L).map L.mkQ) <
        orderOf (p : ZMod q) :=
    (Nat.sub_le _ _).trans_lt (finrank_saturation_lt_order_of_active hG hc ρ L hd K hK)
  rw [saturatedProjectionAction_eq_one_iff_restrict_of_small_jump hG hc ρ L hd hJK hj]
  constructor
  · intro ht g hg
    change χ g = 1
    have h := DFunLike.congr_fun ht (⟨g.val, hg⟩ : J)
    exact (he g).mpr h
  · intro ht
    apply MonoidHom.ext
    intro g
    exact (he ⟨g.val, hJK g.property⟩).mp (ht g.property)

/-- If an active projection loses its action after enlarging the
projection, the saturation grows by at least the full moving dimension. -/
theorem order_le_saturation_jump_of_active_becomes_trivial {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    {J K : Subgroup G} (hJK : J ≤ K)
    (hJ : saturatedProjectionAction ρ L J ≠ 1)
    (hK : (saturatedProjectionAction ρ L K).comp (Subgroup.inclusion hJK) = 1) :
    orderOf (p : ZMod q) ≤
      Module.finrank (ZMod p) ((invariantSpan (ρ.comp K.subtype) L).map L.mkQ) -
        Module.finrank (ZMod p) ((invariantSpan (ρ.comp J.subtype) L).map L.mkQ) := by
  apply le_of_not_gt
  intro hj
  exact hJ ((saturatedProjectionAction_eq_one_iff_restrict_of_small_jump hG hc ρ L hd hJK hj).mpr hK)

/-- Local detecting characters have the same kernel on overlaps,
regardless of the chosen characters on the two active projections. -/
theorem projection_character_kernels_eq_on_overlap {G F V A : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V] [Group A]
    (ρ : G →* V ≃ₗ[F] V) (L : Submodule F V)
    {J K : Subgroup G} (χ : J →* A) (ψ : K →* A)
    (hχ : ∀ U : Subgroup G, U ≤ J → (saturatedProjectionAction ρ L U = 1 ↔ U.subgroupOf J ≤ χ.ker))
    (hψ : ∀ U : Subgroup G, U ≤ K → (saturatedProjectionAction ρ L U = 1 ↔ U.subgroupOf K ≤ ψ.ker)) :
    (χ.comp (Subgroup.inclusion (inf_le_left : J ⊓ K ≤ J))).ker =
      (ψ.comp (Subgroup.inclusion (inf_le_right : J ⊓ K ≤ K))).ker := by
  ext x
  let U := Subgroup.zpowers x.val
  have hUJ : U ≤ J := Subgroup.zpowers_le.mpr x.property.1
  have hUK : U ≤ K := Subgroup.zpowers_le.mpr x.property.2
  have hz {T : Subgroup G} (φ : T →* A) (hT : U ≤ T) :
      U.subgroupOf T ≤ φ.ker ↔ φ ⟨x.val, hT (Subgroup.mem_zpowers x.val)⟩ = 1 := by
    constructor
    · intro h
      exact h (Subgroup.mem_zpowers x.val)
    · intro h g hg
      obtain ⟨n, hn⟩ := hg
      have hh : (⟨x.val, hT (Subgroup.mem_zpowers x.val)⟩ : T) ^ n = g := by
        apply Subtype.ext
        exact hn
      rw [← hh]
      exact φ.ker.zpow_mem h n
  exact (hz χ hUJ).symm.trans ((hχ U hUJ).symm.trans ((hψ U hUK).trans (hz ψ hUK)))

/-- Joining two distinct maximal active projections absorbs a full
moving block beyond the saturation already absorbed at either one. -/
theorem order_add_max_le_saturation_of_join_of_maximal_active {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    {J K : Subgroup G}
    (hJ : saturatedProjectionAction ρ L J ≠ 1)
    (hK : saturatedProjectionAction ρ L K ≠ 1)
    (hmaxJ : ∀ U : Subgroup G, J < U → saturatedProjectionAction ρ L U = 1)
    (hmaxK : ∀ U : Subgroup G, K < U → saturatedProjectionAction ρ L U = 1)
    (hne : J ≠ K) :
    let s (U : Subgroup G) := Module.finrank (ZMod p) ((invariantSpan (ρ.comp U.subtype) L).map L.mkQ)
    orderOf (p : ZMod q) + max (s J) (s K) ≤ s (J ⊔ K) := by
  have hJK : ¬ J ≤ K := fun h => hK (hmaxJ K (lt_of_le_of_ne h hne))
  have hKJ : ¬ K ≤ J := fun h => hJ (hmaxK J (lt_of_le_of_ne h hne.symm))
  have hjoin := hmaxJ (J ⊔ K) (lt_of_le_not_ge le_sup_left (fun h => hKJ (le_sup_right.trans h)))
  have hj := order_le_saturation_jump_of_active_becomes_trivial hG hc ρ L hd
    (show J ≤ J ⊔ K from le_sup_left) hJ (by rw [hjoin]; rfl)
  have hk := order_le_saturation_jump_of_active_becomes_trivial hG hc ρ L hd
    (show K ≤ J ⊔ K from le_sup_right) hK (by rw [hjoin]; rfl)
  have hm : 0 < orderOf (p : ZMod q) := by omega
  dsimp only
  omega

/-- The subgroup preserving the bottom subspace in both directions. -/
def linearSubspaceStabilizer {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (ρ : G →* V ≃ₗ[F] V) (L : Submodule F V) : Subgroup G where
  carrier := {g | (∀ v ∈ L, ρ g v ∈ L) ∧ (∀ v ∈ L, ρ g⁻¹ v ∈ L)}
  one_mem' := by
    constructor
    · intro v hv
      rw [map_one]
      exact hv
    · intro v hv
      rw [inv_one, map_one]
      exact hv
  mul_mem' {g h} hg hh := by
    constructor
    · intro v hv
      rw [map_mul, LinearEquiv.mul_apply]
      exact hg.1 _ (hh.1 v hv)
    · intro v hv
      rw [mul_inv_rev, map_mul, LinearEquiv.mul_apply]
      exact hh.2 _ (hg.2 v hv)
  inv_mem' {g} hg := ⟨hg.2, fun v hv => by simpa only [inv_inv] using hg.1 v hv⟩

/-- At the first active dimension, every active projection preserves the
bottom intersection. If any projection is active, its stabilizer is
therefore the greatest active projection. -/
theorem greatest_active_projection_at_exact_degree {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = orderOf (p : ZMod q))
    (hact : ∃ J : Subgroup G, saturatedProjectionAction ρ L J ≠ 1) :
    saturatedProjectionAction ρ L (linearSubspaceStabilizer ρ L) ≠ 1 ∧
      ∀ J : Subgroup G, saturatedProjectionAction ρ L J ≠ 1 → J ≤ linearSubspaceStabilizer ρ L := by
  let F := ZMod p
  let S := linearSubspaceStabilizer ρ L
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro hz
    exact ((Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm)
      ((ZMod.natCast_eq_zero_iff p q).mp hz)
  have hm : 0 < orderOf (p : ZMod q) := (isUnit_iff_ne_zero.mpr hp0).isOfFinOrder.orderOf_pos
  have hd' : Module.finrank F (V ⧸ L) < 2 * orderOf (p : ZMod q) := by
    change Module.finrank (ZMod p) (V ⧸ L) < _
    omega
  have hS (J : Subgroup G) (hJ : saturatedProjectionAction ρ L J ≠ 1) : J ≤ S := by
    let σ := ρ.comp J.subtype
    let M := invariantSpan σ L
    let τ := saturatedProjectionAction ρ L J
    have hl : L ≤ M := le_invariantSpan σ L
    let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
    let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
    have hw := finrank_averaging_kernel_eq_order_of_lt_two_order (hG.to_subgroup J) τ hr
      ((finrank_quotient_le_of_le hl).trans_lt hd') hJ
    have hdim : orderOf (p : ZMod q) ≤ Module.finrank F (V ⧸ M) :=
      hw ▸ Submodule.finrank_le _
    have hsum := (M.map L.mkQ).finrank_quotient_add_finrank
    rw [(Submodule.quotientQuotientEquivQuotient L M hl).finrank_eq] at hsum
    have hz : Module.finrank F (M.map L.mkQ) = 0 := by
      dsimp [F] at hdim hsum ⊢
      omega
    have he : M = L := by
      apply le_antisymm _ hl
      have hh := finrank_map_mkQ_add L M hl
      rw [hz, zero_add] at hh
      exact (Submodule.eq_of_le_of_finrank_le hl hh.symm.le).symm.le
    intro g hg
    have hInv (x : J) : ∀ v ∈ L, ρ x.val v ∈ L := by
      intro v hv
      have ho : ρ x.val v ∈ M := invariantSpan_invariant σ L x v (hl hv)
      exact he ▸ ho
    exact ⟨hInv ⟨g, hg⟩, hInv ⟨g⁻¹, J.inv_mem hg⟩⟩
  refine ⟨?_, hS⟩
  intro ht
  obtain ⟨J, hJ⟩ := hact
  have hJS := hS J hJ
  have hInv : invariantSpan (ρ.comp S.subtype) L = L :=
    le_antisymm (invariantSpan_le (ρ.comp S.subtype) le_rfl (fun g => g.property.1))
      (le_invariantSpan (ρ.comp S.subtype) L)
  have hh := order_le_saturation_jump_of_active_becomes_trivial hG hc ρ L hd' hJS hJ (by rw [ht]; rfl)
  have hmap : L.map L.mkQ = ⊥ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr ?_) bot_le
    change L ≤ L.mkQ.ker
    rw [Submodule.ker_mkQ]
  rw [hInv, hmap, finrank_bot, Nat.zero_sub] at hh
  omega

/-- At the first active dimension, a fiber over a strictly larger
kernel intersection has multiplicity one. -/
theorem splitCoordinateMultiplicity_eq_one_of_lt_intersection_at_exact_degree {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = orderOf (p : ZMod q))
    (z : SplitIntervalCoordinates Y ρ L) (hz : L < z.val.2) :
    splitCoordinateMultiplicity Y ρ L z = 1 := by
  let F := ZMod p
  let J := z.val.1
  let D := z.val.2
  let τ := quotientModuleAction (ρ.comp J.subtype) D (fun j => z.property.2.2 j.val j.property)
  let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
  have hh := D.finrank_quotient_add_finrank
  have hl := L.finrank_quotient_add_finrank
  have hlt : Module.finrank F L < Module.finrank F D := Submodule.finrank_lt_finrank_of_lt hz
  have hdeg : Module.finrank F (V ⧸ D) < orderOf (p : ZMod q) := by
    dsimp [F] at hh hl hlt ⊢
    omega
  have hτ : τ = 1 := pgroup_linear_action_eq_one_of_small_degree (hG.to_subgroup J) hc
    (prime_not_dvd_pow_sub_one_of_lt_order hdeg) τ
  let A := linear_fixed_submodule (Y.subgroupOf J) τ
  have hU : (linear_fixed_submodule ⊤ τ).comap A.subtype = ⊤ := by
    have htop : linear_fixed_submodule ⊤ τ = ⊤ := by
      rw [hτ]
      exact top_unique fun _ _ _ _ => rfl
    rw [htop, Submodule.comap_top]
  change Nat.card (A ⧸ (linear_fixed_submodule ⊤ τ).comap A.subtype) = 1
  rw [hU, Nat.card_unique]

/-- In dimension at least four, the two-dimensional graphs together
with the whole space already give at least the field power plus one. -/
theorem prime_pow_finrank_add_one_le_card_submodules {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : 4 ≤ Module.finrank (ZMod p) V) :
    p ^ Module.finrank (ZMod p) V + 1 ≤ Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let d := Module.finrank F V
  have hd' : 4 ≤ d := hd
  let A := Fin 2 → F
  let B := Fin (d - 2) → F
  have ha : Module.finrank F A = 2 := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hb : Module.finrank F B = d - 2 := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have he : Module.finrank F (A × B) = Module.finrank F V := by
    rw [Module.finrank_prod, ha, hb]
    change 2 + (d - 2) = d
    omega
  let e : (A × B) ≃ₗ[F] V := LinearEquiv.ofFinrankEq _ _ he
  let graph (f : A →ₗ[F] B) := ((LinearMap.id : A →ₗ[F] A).prod f).range
  have hgraph : Function.Injective graph := by
    intro f g h
    apply LinearMap.ext
    intro x
    have hh : (x, f x) ∈ graph g := h ▸ (show (x, f x) ∈ graph f from ⟨x, rfl⟩)
    obtain ⟨y, hy⟩ := hh
    have hyx : y = x := congrArg Prod.fst hy
    subst y
    exact (congrArg Prod.snd hy).symm
  have hne (f : A →ₗ[F] B) : graph f ≠ ⊤ := by
    intro h
    let x : B := fun _ => 1
    have hmem : (0, x) ∈ graph f := h.symm ▸ Submodule.mem_top
    obtain ⟨y, hy⟩ := hmem
    have hy0 : y = 0 := congrArg Prod.fst hy
    have hyx : f y = x := congrArg Prod.snd hy
    rw [hy0, map_zero] at hyx
    have hzero : (0 : F) = 1 := congrFun hyx ⟨0, by omega⟩
    exact zero_ne_one hzero
  let f : Option (A →ₗ[F] B) → Submodule F (A × B) := fun x => x.elim ⊤ graph
  have hf : Function.Injective f := by
    rintro (_ | x) (_ | y) h
    · rfl
    · exact (hne y h.symm).elim
    · exact (hne x h).elim
    · exact congrArg some (hgraph h)
  let : Fintype A := Fintype.ofFinite _
  let : Finite (A →ₗ[F] B) := Finite.of_injective (fun f : A →ₗ[F] B => (f : A → B)) DFunLike.coe_injective
  have hcard : Nat.card (A →ₗ[F] B) = p ^ (2 * (d - 2)) := by
    rw [← Nat.card_congr ((Module.finBasis F A).constr F (M' := B)).toEquiv, Nat.card_fun,
      Nat.card_fin, ha, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := F)]
    rw [show Fintype.card F = p from ZMod.card p, ← pow_mul, Nat.mul_comm]
  have hOne : Nat.card (PUnit : Type) = 1 := Nat.card_unique
  have hbound := Nat.card_le_card_of_injective f hf
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} (A →ₗ[F] B)), Nat.card_sum, hOne, hcard] at hbound
  have hm : p ^ d ≤ p ^ (2 * (d - 2)) :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
  exact (Nat.add_le_add_right hm 1).trans
    (hbound.trans_eq (Nat.card_congr (Submodule.orderIsoMapComap e).toEquiv))

set_option maxHeartbeats 1300000 in
/-- At the first active dimension an active projection permits only
the bottom and full kernel intersections. -/
theorem kernel_intersection_eq_bottom_or_top_at_exact_degree {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = orderOf (p : ZMod q))
    (z : SplitIntervalCoordinates Y ρ L) (hz : saturatedProjectionAction ρ L z.val.1 ≠ 1) :
    z.val.2 = L ∨ z.val.2 = ⊤ := by
  let F := ZMod p
  let J := z.val.1
  let D := z.val.2
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let A := linear_fixed_submodule ⊤ τ
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  have hJ := (greatest_active_projection_at_exact_degree hG hc ρ L hd ⟨J, hz⟩).2 J hz
  have hL : ∀ g : J, ∀ v ∈ L, σ g v ∈ L := fun g => (hJ g.property).1
  have hm : M = L := le_antisymm (invariantSpan_le σ le_rfl hL) (le_invariantSpan σ L)
  have hcq : (p : ZMod q) ≠ 0 := fun h =>
    ((Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm) ((ZMod.natCast_eq_zero_iff p q).mp h)
  have hp0 : 0 < orderOf (p : ZMod q) := (isUnit_iff_ne_zero.mpr hcq).isOfFinOrder.orderOf_pos
  have hd' : Module.finrank F (V ⧸ L) < 2 * orderOf (p : ZMod q) := by
    change Module.finrank (ZMod p) (V ⧸ L) < _
    omega
  have hdeg : Module.finrank F (V ⧸ M) = orderOf (p : ZMod q) := by rw [hm]; exact hd
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hw : W = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_averaging_kernel_eq_order_of_lt_two_order (hG.to_subgroup J) τ hr
      ((finrank_quotient_le_of_le (le_invariantSpan σ L)).trans_lt hd') hz).trans hdeg.symm)
  have ha : A = ⊥ := by
    have hh := (isCompl_fixed_averaging_kernel (⊤ : Subgroup J) τ hr).disjoint
    change Disjoint A W at hh
    rwa [hw, disjoint_iff, inf_top_eq] at hh
  have hs := saturated_kernel_intersection_fixed_or_sup_moving hG hc Y ρ L hd' z
  change D.map M.mkQ = D.map M.mkQ ⊓ A ∨ D.map M.mkQ = (D.map M.mkQ ⊓ A) ⊔ W at hs
  rw [ha, hw, inf_bot_eq, bot_sup_eq] at hs
  have hMD := invariantSpan_le σ z.property.2.1 (fun g => z.property.2.2 g.val g.property)
  have hpre : (D.map M.mkQ).comap M.mkQ = D := by
    rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hMD]
  rcases hs with h | h
  · left
    rw [h, Submodule.comap_bot, Submodule.ker_mkQ, hm] at hpre
    exact hpre.symm
  · right
    rw [h, Submodule.comap_top] at hpre
    exact hpre.symm

/-- A coordinate fiber is bounded by the size of its coefficient quotient. -/
theorem splitCoordinateMultiplicity_le_prime_pow_intersection_codimension {G V : Type*}
    [Group G] [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (z : SplitIntervalCoordinates Y ρ L) :
    splitCoordinateMultiplicity Y ρ L z ≤ p ^ Module.finrank (ZMod p) (V ⧸ z.val.2) := by
  let F := ZMod p
  let J := z.val.1
  let D := z.val.2
  let τ := quotientModuleAction (ρ.comp J.subtype) D (fun g => z.property.2.2 g.val g.property)
  let A := linear_fixed_submodule (Y.subgroupOf J) τ
  let U := (linear_fixed_submodule ⊤ τ).comap A.subtype
  let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
  let : Finite (A ⧸ U) := Finite.of_surjective U.mkQ U.mkQ_surjective
  let : Fintype (A ⧸ U) := Fintype.ofFinite _
  change Nat.card (A ⧸ U) ≤ _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
  have hu := U.finrank_quotient_add_finrank
  have ha : Module.finrank F (A ⧸ U) ≤ Module.finrank F A := by
    dsimp [F] at hu ⊢
    omega
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (ha.trans (Submodule.finrank_le A))

/-- A coordinate fiber has at most as many points as the full
relative coefficient quotient. -/
theorem splitCoordinateMultiplicity_le_prime_pow_relative_dimension {G V : Type*}
    [Group G] [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (z : SplitIntervalCoordinates Y ρ L) :
    splitCoordinateMultiplicity Y ρ L z ≤ p ^ Module.finrank (ZMod p) (V ⧸ L) := by
  exact (splitCoordinateMultiplicity_le_prime_pow_intersection_codimension Y ρ L z).trans
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (finrank_quotient_le_of_le z.property.2.1))

/-- The relative fixed-space quotient is at most as large as the
moving block of the acting group. -/
theorem relative_fixed_quotient_card_le_averaging_kernel {G V : Type*}
    [Group G] [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) [Fintype (⊤ : Subgroup G)] (ρ : G →* V ≃ₗ[ZMod p] V)
    (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0) :
    let A := linear_fixed_submodule Y ρ
    let U := (linear_fixed_submodule ⊤ ρ).comap A.subtype
    Nat.card (A ⧸ U) ≤ p ^ Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker := by
  let F := ZMod p
  let A := linear_fixed_submodule Y ρ
  let B := linear_fixed_submodule ⊤ ρ
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  let U := B.comap A.subtype
  have hBA : B ≤ A := fun _ hv g _ => hv g (Subgroup.mem_top g)
  have hU : Module.finrank F U = Module.finrank F B :=
    (Submodule.comapSubtypeEquivOfLe hBA).finrank_eq
  have hq := U.finrank_quotient_add_finrank
  have hV := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ ρ hr)
  have hA := Submodule.finrank_le A
  have hd : Module.finrank F (A ⧸ U) ≤ Module.finrank F W := by
    change Module.finrank F B + Module.finrank F W = Module.finrank F V at hV
    dsimp [F] at hq hV hU hA ⊢
    omega
  let : Finite (A ⧸ U) := Finite.of_surjective U.mkQ U.mkQ_surjective
  let : Fintype (A ⧸ U) := Fintype.ofFinite _
  change Nat.card (A ⧸ U) ≤ p ^ Module.finrank F W
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hd

/-- An equivariant surjection maps the moving block onto the target
moving block whenever the averaging operator is defined at invertible order. -/
theorem averaging_kernel_map_eq_of_equivariant_surjective {G F V W : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [Fintype (⊤ : Subgroup G)] (ρ : G →* V ≃ₗ[F] V) (σ : G →* W ≃ₗ[F] W)
    (hr : (Fintype.card (⊤ : Subgroup G) : F) ≠ 0)
    (f : V →ₗ[F] W) (hf : Function.Surjective f) (he : ∀ g v, f (ρ g v) = σ g (f v)) :
    (subgroup_average (⊤ : Subgroup G) ρ).ker.map f =
      (subgroup_average (⊤ : Subgroup G) σ).ker := by
  let T := subgroup_average (⊤ : Subgroup G) ρ
  let U := subgroup_average (⊤ : Subgroup G) σ
  have hav (v : V) : f (T v) = U (f v) := by
    change f (subgroup_average ⊤ ρ v) = subgroup_average ⊤ σ (f v)
    rw [subgroup_average_apply, subgroup_average_apply, map_smul, map_sum]
    simp only [he]
  refine le_antisymm ?_ ?_
  · rintro w ⟨v, hv, rfl⟩
    change T v = 0 at hv
    change U (f v) = 0
    rw [← hav, hv, map_zero]
  · intro w hw
    obtain ⟨v, rfl⟩ := hf w
    change U (f v) = 0 at hw
    have hid : T (T v) = T v :=
      subgroup_average_eq_self_of_fixed _ ρ hr _ (subgroup_average_fixed _ ρ v)
    refine Submodule.mem_map.mpr ⟨v - T v, ?_, ?_⟩
    · change T (v - T v) = 0
      rw [map_sub, hid, sub_self]
    · rw [map_sub, hav, hw, sub_zero]

/-- A coordinate fiber is bounded by the power of the moving dimension
that remains after quotienting by the kernel intersection. -/
theorem splitCoordinateMultiplicity_le_saturated_moving_codim_power {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (z : SplitIntervalCoordinates Y ρ L) [Fintype (⊤ : Subgroup z.val.1)] :
    let τ := saturatedProjectionAction ρ L z.val.1
    let M := invariantSpan (ρ.comp z.val.1.subtype) L
    let W := (subgroup_average (⊤ : Subgroup z.val.1) τ).ker
    splitCoordinateMultiplicity Y ρ L z ≤
      p ^ (Module.finrank (ZMod p) W - Module.finrank (ZMod p) (z.val.2.map M.mkQ ⊓ W : Submodule _ _)) := by
  let J := z.val.1
  let ρ' := ρ.comp J.subtype
  let M := invariantSpan ρ' L
  let D := z.val.2
  let α := saturatedProjectionAction ρ L J
  let β := quotientModuleAction ρ' D (fun g => z.property.2.2 g.val g.property)
  have hMD := invariantSpan_le ρ' z.property.2.1 (fun g => z.property.2.2 g.val g.property)
  let f := M.mapQ D LinearMap.id hMD
  have hf : Function.Surjective f := by
    intro w
    obtain ⟨v, rfl⟩ := D.mkQ_surjective w
    exact ⟨M.mkQ v, rfl⟩
  have he (g : J) (v : V ⧸ M) : f (α g v) = β g (f v) := by
    obtain ⟨x, rfl⟩ := M.mkQ_surjective v
    rfl
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  refine (relative_fixed_quotient_card_le_averaging_kernel (Y.subgroupOf J) β hr).trans ?_
  apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
  rw [← averaging_kernel_map_eq_of_equivariant_surjective α β hr f hf he]
  let W := (subgroup_average (⊤ : Subgroup J) α).ker
  have hk : f.ker = D.map M.mkQ := by
    change (M.mapQ D LinearMap.id hMD).ker = D.map M.mkQ
    rw [Submodule.ker_mapQ, Submodule.comap_id]
  have hx := LinearMap.finrank_range_add_finrank_ker (f.comp W.subtype)
  have hi := (Submodule.comapSubtypeEquivOfLe
    (show D.map M.mkQ ⊓ W ≤ W from inf_le_right)).finrank_eq
  rw [Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq] at hi
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, hk, hi] at hx
  change Module.finrank (ZMod p) (W.map f) ≤
    Module.finrank (ZMod p) W - Module.finrank (ZMod p) (D.map M.mkQ ⊓ W : Submodule _ _)
  omega

/-- The saturated moving dimension alone also bounds a coordinate fiber. -/
theorem splitCoordinateMultiplicity_le_saturated_moving_power {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (z : SplitIntervalCoordinates Y ρ L) [Fintype (⊤ : Subgroup z.val.1)] :
    let τ := saturatedProjectionAction ρ L z.val.1
    splitCoordinateMultiplicity Y ρ L z ≤
      p ^ Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup z.val.1) τ).ker := by
  refine (splitCoordinateMultiplicity_le_saturated_moving_codim_power hG hc Y ρ L z).trans ?_
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.sub_le _ _)

/-- Count subspaces independently in two complementary blocks. -/
theorem card_submodule_mul_le_of_isCompl_of_bound {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {A W : Submodule (ZMod p) V} (h : IsCompl A W)
    {n : ℕ} (hW : n ≤ Nat.card (Submodule (ZMod p) W)) :
    Nat.card (Submodule (ZMod p) A) * n ≤
      Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let f (z : Submodule F A × Submodule F W) := z.1.prod z.2
  have hf : Function.Injective f := by
    intro x y he
    have h₁ := congrArg (fun U : Submodule F (A × W) => U.map (LinearMap.fst F A W)) he
    have h₂ := congrArg (fun U : Submodule F (A × W) => U.map (LinearMap.snd F A W)) he
    change (x.1.prod x.2).map (LinearMap.fst F A W) = (y.1.prod y.2).map (LinearMap.fst F A W) at h₁
    change (x.1.prod x.2).map (LinearMap.snd F A W) = (y.1.prod y.2).map (LinearMap.snd F A W) at h₂
    exact Prod.ext (by simpa only [Submodule.prod_map_fst] using h₁)
      (by simpa only [Submodule.prod_map_snd] using h₂)
  have he := Nat.card_congr (Submodule.orderIsoMapComap (A.prodEquivOfIsCompl W h)).toEquiv
  calc
    _ ≤ Nat.card (Submodule F A) * Nat.card (Submodule F W) :=
      Nat.mul_le_mul_left _ hW
    _ = Nat.card (Submodule F A × Submodule F W) := (Nat.card_prod _ _).symm
    _ ≤ Nat.card (Submodule F (A × W)) := Nat.card_le_card_of_injective f hf
    _ = Nat.card (Submodule F V) := he

theorem card_submodule_mul_pow_add_one_le_of_isCompl_of_bound {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {A W : Submodule (ZMod p) V} (h : IsCompl A W)
    (hW : p ^ Module.finrank (ZMod p) W + 1 ≤ Nat.card (Submodule (ZMod p) W)) :
    Nat.card (Submodule (ZMod p) A) * (p ^ Module.finrank (ZMod p) W + 1) ≤
      Nat.card (Submodule (ZMod p) V) :=
  card_submodule_mul_le_of_isCompl_of_bound h hW

/-- Complementary fixed and moving blocks provide independent subspace
coordinates, and a moving block of dimension at least four has room
for its field power plus one choices. -/
theorem card_submodule_mul_pow_add_one_le_of_isCompl {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {A W : Submodule (ZMod p) V} (h : IsCompl A W)
    (hd : 4 ≤ Module.finrank (ZMod p) W) :
    Nat.card (Submodule (ZMod p) A) * (p ^ Module.finrank (ZMod p) W + 1) ≤
      Nat.card (Submodule (ZMod p) V) := by
  exact card_submodule_mul_pow_add_one_le_of_isCompl_of_bound h
    (prime_pow_finrank_add_one_le_card_submodules hd)

/-- Graphs of linear maps give a lower bound at any specified subspace dimension. -/
theorem prime_pow_mul_le_card_submodules_finrank {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {k : ℕ} (hk : k ≤ Module.finrank (ZMod p) V) :
    p ^ (k * (Module.finrank (ZMod p) V - k)) ≤
      Nat.card {U : Submodule (ZMod p) V // Module.finrank (ZMod p) U = k} := by
  let F := ZMod p
  let d := Module.finrank F V
  let A := Fin k → F
  let B := Fin (d - k) → F
  have ha : Module.finrank F A = k := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hb : Module.finrank F B = d - k := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have he : Module.finrank F (A × B) = Module.finrank F V := by
    rw [Module.finrank_prod, ha, hb]
    exact Nat.add_sub_of_le hk
  let e : (A × B) ≃ₗ[F] V := LinearEquiv.ofFinrankEq _ _ he
  let g (f : A →ₗ[F] B) := ((LinearMap.id : A →ₗ[F] A).prod f).range
  have hg : Function.Injective g := by
    intro f h he
    apply LinearMap.ext
    intro x
    have hh : (x, f x) ∈ g h := he ▸ (show (x, f x) ∈ g f from ⟨x, rfl⟩)
    obtain ⟨y, hy⟩ := hh
    have hyx : y = x := congrArg Prod.fst hy
    subst y
    exact (congrArg Prod.snd hy).symm
  let f (φ : A →ₗ[F] B) : {U : Submodule F V // Module.finrank F U = k} :=
    ⟨(g φ).map e.toLinearMap, by
      rw [LinearEquiv.finrank_map_eq]
      exact (LinearEquiv.ofInjective ((LinearMap.id : A →ₗ[F] A).prod φ)
        (fun _ _ h => congrArg Prod.fst h)).finrank_eq.symm.trans ha⟩
  have hf : Function.Injective f := fun _ _ h =>
    hg (Submodule.map_injective_of_injective e.injective (congrArg Subtype.val h))
  have hcard : Nat.card (A →ₗ[F] B) = p ^ (k * (d - k)) := by
    rw [← Nat.card_congr ((Module.finBasis F A).constr F (M' := B)).toEquiv, Nat.card_fun,
      Nat.card_fin, ha, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := F)]
    rw [show Fintype.card F = p from ZMod.card p, ← pow_mul, Nat.mul_comm]
  exact hcard.symm.trans_le (Nat.card_le_card_of_injective f hf)

/-- Distinct positive nonfull ranks, together with the zero and full
subspaces, form disjoint subsets of the subspace lattice. -/
theorem card_submodules_two_finranks_add_two_le {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hl : l < Module.finrank (ZMod p) V) :
    Nat.card {U : Submodule (ZMod p) V // Module.finrank (ZMod p) U = k} +
      Nat.card {U : Submodule (ZMod p) V // Module.finrank (ZMod p) U = l} + 2 ≤
        Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let S (i : ℕ) := {U : Submodule F V // Module.finrank F U = i}
  let f : (S k ⊕ S l) ⊕ Bool → Submodule F V :=
    Sum.elim (Sum.elim Subtype.val Subtype.val) (fun b => if b then ⊤ else ⊥)
  have hlo : 0 < l := hk.trans hkl
  have hkt : k < Module.finrank (ZMod p) V := hkl.trans hl
  have hpos : 0 < Module.finrank (ZMod p) V := hlo.trans hl
  have hfr (u : (S k ⊕ S l) ⊕ Bool) :
      Module.finrank F (f u) = u.elim (Sum.elim (fun _ => k) (fun _ => l))
        (fun b => if b then Module.finrank F V else 0) := by
    rcases u with (u | u) | b
    · exact u.property
    · exact u.property
    · cases b
      · exact finrank_bot F V
      · exact finrank_top F V
  have hf : Function.Injective f := by
    intro x y he
    have h := (hfr x).symm.trans ((congrArg (fun U : Submodule F V => Module.finrank F U) he).trans (hfr y))
    change 0 < Module.finrank F V at hpos
    change l < Module.finrank F V at hl
    change k < Module.finrank F V at hkt
    rcases x with (x | x) | x <;> rcases y with (y | y) | y
    · exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext he))
    · dsimp at h; omega
    · cases y <;> dsimp at h <;> omega
    · dsimp at h; omega
    · exact congrArg Sum.inl (congrArg Sum.inr (Subtype.ext he))
    · cases y <;> dsimp at h <;> omega
    · cases x <;> dsimp at h <;> omega
    · cases x <;> dsimp at h <;> omega
    · cases x <;> cases y <;> dsimp at h <;> first | rfl | omega
  have hh := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hh
  exact hh

/-- Distinct positive nonfull ranks give disjoint graph counts, with
two additional choices for the zero and whole subspaces. -/
theorem two_graph_ranks_add_two_le_card_submodules {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {k l : ℕ} (hk : 0 < k) (hkl : k < l)
    (hl : l < Module.finrank (ZMod p) V) :
    p ^ (k * (Module.finrank (ZMod p) V - k)) +
      p ^ (l * (Module.finrank (ZMod p) V - l)) + 2 ≤ Nat.card (Submodule (ZMod p) V) := by
  exact (Nat.add_le_add_right (Nat.add_le_add
    (prime_pow_mul_le_card_submodules_finrank (hkl.trans hl).le)
    (prime_pow_mul_le_card_submodules_finrank hl.le)) 2).trans
      (card_submodules_two_finranks_add_two_le hk hkl hl)

/-- Choosing an ordered basis bounds the number of specified-rank
subspaces by the number of tuples of that length. -/
theorem card_submodules_finrank_le_pow_finrank_mul {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (k : ℕ) :
    Nat.card {U : Submodule (ZMod p) V // Module.finrank (ZMod p) U = k} ≤
      p ^ (Module.finrank (ZMod p) V * k) := by
  let F := ZMod p
  let S := {U : Submodule F V // Module.finrank F U = k}
  let b (U : S) := Module.finBasisOfFinrankEq F U.val U.property
  let f (U : S) (i : Fin k) : V := (b U i).val
  have hs (U : S) : Submodule.span F (Set.range (f U)) = U.val := by
    have hh := congrArg (fun D : Submodule F U.val => D.map U.val.subtype) (b U).span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hh
  have hf : Function.Injective f := by
    intro U W he
    apply Subtype.ext
    rw [← hs U, ← hs W, he]
  have h := Nat.card_le_card_of_injective f hf
  let : Fintype V := Fintype.ofFinite _
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := V),
    Module.card_eq_pow_finrank (K := F), ZMod.card, ← pow_mul] at h
  exact h

/-- Duality gives the same tuple bound in terms of codimension. -/
theorem card_submodules_finrank_le_pow_finrank_mul_codim {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (k : ℕ) :
    Nat.card {U : Submodule (ZMod p) V // Module.finrank (ZMod p) U = k} ≤
      p ^ (Module.finrank (ZMod p) V * (Module.finrank (ZMod p) V - k)) := by
  let F := ZMod p
  let T := Module.Dual F V
  let : Finite T := Finite.of_injective (fun t : T => (t : V → F)) DFunLike.coe_injective
  let S := {U : Submodule F V // Module.finrank F U = k}
  let S' := {U : Submodule F T // Module.finrank F U = Module.finrank F V - k}
  let f (U : S) : S' := ⟨U.val.dualAnnihilator, by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U.val
    rw [U.property] at h
    change k + Module.finrank F U.val.dualAnnihilator = Module.finrank F V at h
    change Module.finrank F U.val.dualAnnihilator = Module.finrank F V - k
    rw [← h, Nat.add_sub_cancel_left]⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (Subspace.dualAnnihilator_inj.mp (congrArg (fun U : S' => U.val) h))
  have h := card_submodules_finrank_le_pow_finrank_mul (V := T) (p := p) (Module.finrank F V - k)
  change Nat.card S' ≤ p ^ (Module.finrank F (Module.Dual F V) * _) at h
  rw [Subspace.dual_finrank_eq] at h
  exact (Nat.card_le_card_of_injective f hf).trans h

/-- Bounding by tuples in the smaller of rank and codimension gives a
uniform upper bound on the number of subspaces. -/
theorem card_submodule_le_rank_count_mul_pow {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] :
    let d := Module.finrank (ZMod p) V
    Nat.card (Submodule (ZMod p) V) ≤ (d + 1) * p ^ (d * (d / 2)) := by
  let F := ZMod p
  let d := Module.finrank F V
  let f (U : Submodule F V) : Fin (d + 1) :=
    ⟨Module.finrank F U, Nat.lt_succ_of_le (Submodule.finrank_le U)⟩
  have h (k : Fin (d + 1)) : Nat.card {U // f U = k} ≤ p ^ (d * (d / 2)) := by
    let e : {U // f U = k} ≃ {U : Submodule F V // Module.finrank F U = k.val} :=
      Equiv.subtypeEquivRight (fun _ => Fin.ext_iff)
    rw [Nat.card_congr e]
    by_cases hk : k.val ≤ d / 2
    · exact (card_submodules_finrank_le_pow_finrank_mul k.val).trans
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_left d hk))
    · have h' : d - k.val ≤ d / 2 := by omega
      exact (card_submodules_finrank_le_pow_finrank_mul_codim k.val).trans
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_left d h'))
  change Nat.card (Submodule F V) ≤ (d + 1) * p ^ (d * (d / 2))
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  exact (Finset.sum_le_sum (fun k _ => h k)).trans (by simp)

/-- For coefficient dimensions six through eight, the three-dimensional
moving-block count times the fixed-space subspace count fits in the full
coefficient subspace count. -/
theorem card_submodule_mul_pow_three_add_one_le_of_padding {A V : Type*}
    [AddCommGroup A] [Finite A] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) V]
    (hp : 5 ≤ p) (h₆ : 6 ≤ Module.finrank (ZMod p) V)
    (h₉ : Module.finrank (ZMod p) V < 9)
    (hA : Module.finrank (ZMod p) A + 3 ≤ Module.finrank (ZMod p) V) :
    Nat.card (Submodule (ZMod p) A) * (p ^ 3 + 1) ≤ Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let d := Module.finrank F V
  let a := Module.finrank F A
  change 6 ≤ d at h₆
  change d < 9 at h₉
  change a + 3 ≤ d at hA
  have hp0 : 0 < p := by omega
  have hp₃ : p ^ 3 + 1 ≤ 2 * p ^ 3 := by
    have hh := Nat.one_le_pow 3 p hp0
    omega
  have hbound (b : ℕ) (hb : a ≤ b) :
      Nat.card (Submodule F A) * (p ^ 3 + 1) ≤
        (2 * (b + 1)) * p ^ (b * (b / 2) + 3) := by
    have hh := card_submodule_le_rank_count_mul_pow (V := A) (p := p)
    have hpow : p ^ (a * (a / 2)) ≤ p ^ (b * (b / 2)) :=
      Nat.pow_le_pow_right hp0 (Nat.mul_le_mul hb (Nat.div_le_div_right hb))
    calc
      _ ≤ ((b + 1) * p ^ (b * (b / 2))) * (2 * p ^ 3) :=
        Nat.mul_le_mul (hh.trans (Nat.mul_le_mul (Nat.add_le_add_right hb _) hpow)) hp₃
      _ = _ := by rw [pow_add]; ring
  have hcases : d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hcases with h | h | h
  · have hlo := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := 3)
      (show 3 ≤ d by omega)
    change p ^ (3 * (d - 3)) ≤ _ at hlo
    have hlo' : p ^ 9 ≤ Nat.card (Submodule F V) := by
      exact (show p ^ 9 ≤ _ by simpa only [h, show 3 * (6 - 3) = 9 by decide] using hlo).trans
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    have hpow : 8 ≤ p ^ 3 := (by decide : 8 ≤ 5 ^ 3).trans (Nat.pow_le_pow_left hp 3)
    calc
      _ ≤ 8 * p ^ 6 := hbound 3 (by omega)
      _ ≤ p ^ 9 := by
        rw [show 9 = 3 + 6 by decide, pow_add]
        exact Nat.mul_le_mul_right _ hpow
      _ ≤ _ := hlo'
  · have hlo := two_graph_ranks_add_two_le_card_submodules (V := V) (p := p) (k := 3) (l := 4)
      (by decide) (by decide) (show 4 < d by omega)
    have hlo' : p ^ 12 + p ^ 12 + 2 ≤ Nat.card (Submodule F V) := by
      change p ^ (3 * (d - 3)) + p ^ (4 * (d - 4)) + 2 ≤ _ at hlo
      simpa only [h, show 3 * (7 - 3) = 12 by decide, show 4 * (7 - 4) = 12 by decide] using hlo
    calc
      _ ≤ 10 * p ^ 11 := hbound 4 (by omega)
      _ ≤ 2 * p ^ 12 := by
        rw [show 12 = 1 + 11 by decide, pow_add, pow_one, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := (show 2 * p ^ 12 ≤ p ^ 12 + p ^ 12 + 2 by omega).trans hlo'
  · have hlo := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := 4)
      (show 4 ≤ d by omega)
    change p ^ (4 * (d - 4)) ≤ _ at hlo
    have hlo' : p ^ 16 ≤ Nat.card (Submodule F V) := by
      exact (show p ^ 16 ≤ _ by simpa only [h, show 4 * (8 - 4) = 16 by decide] using hlo).trans
        (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    have hpow : 12 ≤ p ^ 3 := (by decide : 12 ≤ 5 ^ 3).trans (Nat.pow_le_pow_left hp 3)
    calc
      _ ≤ 12 * p ^ 13 := hbound 5 (by omega)
      _ ≤ p ^ 16 := by
        rw [show 16 = 3 + 13 by decide, pow_add]
        exact Nat.mul_le_mul_right _ hpow
      _ ≤ _ := hlo'

/-- A space of dimension at most one has at most two subspaces. -/
theorem card_submodule_le_two_of_finrank_le_one {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V ≤ 1) :
    Nat.card (Submodule (ZMod p) V) ≤ 2 := by
  let F := ZMod p
  let f : Bool → Submodule F V := fun b => if b then ⊤ else ⊥
  have hf : Function.Surjective f := by
    intro U
    have hl := Submodule.finrank_le U
    by_cases hz : Module.finrank F U = 0
    · exact ⟨false, (Submodule.finrank_eq_zero.mp hz).symm⟩
    · have he : Module.finrank F U = Module.finrank F V := by
        dsimp [F] at hl hz ⊢
        omega
      exact ⟨true, (Submodule.eq_top_of_finrank_eq he).symm⟩
  have h := Nat.card_le_card_of_surjective f hf
  rwa [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h

/-- In dimension at most two, a singleton span for each vector plus
the whole space suffices to enumerate all subspaces. -/
theorem card_submodule_le_pow_add_one_of_finrank_le_two {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V ≤ 2) :
    Nat.card (Submodule (ZMod p) V) ≤ p ^ Module.finrank (ZMod p) V + 1 := by
  let F := ZMod p
  let f : Option V → Submodule F V := fun x => x.elim ⊤ (fun v => Submodule.span F {v})
  have hf : Function.Surjective f := by
    intro U
    by_cases hu : U = ⊤
    · exact ⟨none, hu.symm⟩
    have hU : Module.finrank F U < Module.finrank F V := by
      have hh := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (show U ≤ ⊤ from le_top) hu)
      rwa [finrank_top] at hh
    by_cases hz : U = ⊥
    · exact ⟨some 0, (Submodule.span_zero_singleton F).trans hz.symm⟩
    · have hne : ¬ Module.finrank F U = 0 := fun h => hz (Submodule.finrank_eq_zero.mp h)
      have h1 : Module.finrank F U = 1 := by
        dsimp [F] at hU hne ⊢
        omega
      have hvec : ∃ v ∈ U, v ≠ 0 := by
        by_contra! h
        apply hz
        apply eq_bot_iff.mpr
        intro x hx
        simpa only [Submodule.mem_bot] using h x hx
      obtain ⟨v, hv, hv0⟩ := hvec
      exact ⟨some v, (eq_span_singleton_of_mem_of_finrank_eq_one h1 hv hv0).symm⟩
  have hOne : Nat.card (PUnit : Type) = 1 := Nat.card_unique
  have h := Nat.card_le_card_of_surjective f hf
  let : Fintype V := Fintype.ofFinite _
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} V), Nat.card_sum, hOne,
    Nat.card_eq_fintype_card (α := V), Module.card_eq_pow_finrank (K := F), ZMod.card] at h
  exact h

/-- A single two-dimensional moving block in relative dimension four
fits in the elementary coefficient space. -/
theorem card_submodule_mul_pow_two_add_one_le_of_four {A V : Type*}
    [AddCommGroup A] [Finite A] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = 4) (hA : Module.finrank (ZMod p) A ≤ 2) :
    Nat.card (Submodule (ZMod p) A) * (p ^ 2 + 1) ≤ Nat.card (Submodule (ZMod p) V) := by
  have hp := (Fact.out : p.Prime).two_le
  have hcount := (card_submodule_le_pow_add_one_of_finrank_le_two hA).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hA) 1)
  have hlo := two_graph_ranks_add_two_le_card_submodules (V := V) (p := p) (k := 1) (l := 2)
    (by decide) (by decide) (by omega)
  rw [hd] at hlo
  change p ^ 3 + p ^ 4 + 2 ≤ Nat.card (Submodule (ZMod p) V) at hlo
  have h₃ : 2 * p ^ 2 ≤ p ^ 3 := by
    rw [show p ^ 3 = p * p ^ 2 from pow_succ' _ _]
    exact Nat.mul_le_mul_right _ hp
  have h₄ : (p ^ 2 + 1) * (p ^ 2 + 1) = p ^ 4 + 2 * p ^ 2 + 1 := by ring
  exact (Nat.mul_le_mul_right _ hcount).trans ((h₄.le.trans (by omega)).trans hlo)

/-- In relative dimension five, graphs absorb the one-block count for
a two-dimensional moving block and any available fixed padding. -/
theorem card_submodule_mul_pow_two_add_one_le_of_five {A V : Type*}
    [AddCommGroup A] [Finite A] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hd : Module.finrank (ZMod p) V = 5)
    (hA : Module.finrank (ZMod p) A ≤ 3) :
    Nat.card (Submodule (ZMod p) A) * (p ^ 2 + 1) ≤ Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let a := Module.finrank F A
  change a ≤ 3 at hA
  have hn := card_submodule_le_rank_count_mul_pow (V := A) (p := p)
  change Nat.card (Submodule F A) ≤ (a + 1) * p ^ (a * (a / 2)) at hn
  have he : a * (a / 2) ≤ 3 := by
    exact (Nat.mul_le_mul hA (Nat.div_le_div_right hA)).trans (by decide)
  have hcount : Nat.card (Submodule F A) ≤ 4 * p ^ 3 :=
    hn.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Fact.out : p.Prime).pos he))
  have hg := two_graph_ranks_add_two_le_card_submodules (V := V) (p := p) (k := 2) (l := 3)
    (by decide) (by decide) (by omega)
  rw [hd] at hg
  change p ^ 6 + p ^ 6 + 2 ≤ Nat.card (Submodule F V) at hg
  have hp₂ : 2 * (p ^ 2 + 1) ≤ p ^ 3 := by
    have hh := Nat.mul_le_mul_right (p ^ 2) hp
    rw [← pow_succ'] at hh
    change 3 * p ^ 2 ≤ p ^ 3 at hh
    have hpp : 2 ≤ p ^ 2 := by nlinarith
    omega
  calc
    _ ≤ 4 * p ^ 3 * (p ^ 2 + 1) := Nat.mul_le_mul_right _ hcount
    _ = (2 * p ^ 3) * (2 * (p ^ 2 + 1)) := by ring
    _ ≤ (2 * p ^ 3) * p ^ 3 := Nat.mul_le_mul_left _ hp₂
    _ = p ^ 6 + p ^ 6 := by ring
    _ ≤ _ := (Nat.le_add_right _ _).trans hg

/-- In relative dimension five, the two-block weighted count has at
most one fixed dimension to account for. -/
theorem card_submodule_mul_two_block_weight_le_of_five {A V : Type*}
    [AddCommGroup A] [Finite A] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = 5) (hA : Module.finrank (ZMod p) A ≤ 1) :
    Nat.card (Submodule (ZMod p) A) * (p ^ 4 + 1 + (p ^ 2 + 1) * p ^ 2) ≤
      Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  have hg := two_graph_ranks_add_two_le_card_submodules (V := V) (p := p) (k := 2) (l := 3)
    (by decide) (by decide) (by omega)
  rw [hd] at hg
  change p ^ 6 + p ^ 6 + 2 ≤ Nat.card (Submodule F V) at hg
  have hp₂ : 4 ≤ p ^ 2 := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 2
  have hpow : p ^ 4 = p ^ 2 * p ^ 2 := by rw [show 4 = 2 + 2 by decide, pow_add]
  have hpow₂ : p ^ 6 = p ^ 2 * p ^ 4 := by rw [show 6 = 2 + 4 by decide, pow_add]
  calc
    _ ≤ 2 * (p ^ 4 + 1 + (p ^ 2 + 1) * p ^ 2) :=
      Nat.mul_le_mul_right _ (card_submodule_le_two_of_finrank_le_one hA)
    _ ≤ p ^ 6 + p ^ 6 + 2 := by
      rw [hpow₂, hpow]
      nlinarith
    _ ≤ _ := hg

/-- For moving dimensions two and three, at least one additional
dimension supplies enough subspaces to count the fixed and moving choices. -/
theorem card_submodule_mul_pow_add_one_le_of_small_moving_and_padding {A V : Type*}
    [AddCommGroup A] [Finite A] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) V] {m : ℕ}
    (hm₂ : 2 ≤ m) (hm₃ : m ≤ 3)
    (hd₁ : m < Module.finrank (ZMod p) V)
    (hd₂ : Module.finrank (ZMod p) V < 2 * m)
    (hA : Module.finrank (ZMod p) A + m ≤ Module.finrank (ZMod p) V) :
    Nat.card (Submodule (ZMod p) A) * (p ^ m + 1) ≤ Nat.card (Submodule (ZMod p) V) := by
  let d := Module.finrank (ZMod p) V
  change m < d at hd₁
  change d < 2 * m at hd₂
  change Module.finrank (ZMod p) A + m ≤ d at hA
  have hc : (m = 2 ∧ d = 3) ∨ (m = 3 ∧ d = 4) ∨ (m = 3 ∧ d = 5) := by omega
  rcases hc with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have hh := two_graph_ranks_add_two_le_card_submodules (V := V) (p := p) (k := 1) (l := 2)
      (by decide) (by decide) (show 2 < d by omega)
    have hV : p ^ 2 + p ^ 2 + 2 ≤ Nat.card (Submodule (ZMod p) V) := by
      change p ^ (1 * (d - 1)) + p ^ (2 * (d - 2)) + 2 ≤ _ at hh
      simpa only [h, show 1 * (3 - 1) = 2 by decide, show 2 * (3 - 2) = 2 by decide] using hh
    exact (Nat.mul_le_mul_right _ (card_submodule_le_two_of_finrank_le_one (by omega))).trans
      ((by omega : 2 * (p ^ 2 + 1) ≤ p ^ 2 + p ^ 2 + 2).trans hV)
  · have hh := two_graph_ranks_add_two_le_card_submodules (V := V) (p := p) (k := 1) (l := 3)
      (by decide) (by decide) (show 3 < d by omega)
    have hV : p ^ 3 + p ^ 3 + 2 ≤ Nat.card (Submodule (ZMod p) V) := by
      change p ^ (1 * (d - 1)) + p ^ (3 * (d - 3)) + 2 ≤ _ at hh
      simpa only [h, show 1 * (4 - 1) = 3 by decide, show 3 * (4 - 3) = 3 by decide] using hh
    exact (Nat.mul_le_mul_right _ (card_submodule_le_two_of_finrank_le_one (by omega))).trans
      ((by omega : 2 * (p ^ 3 + 1) ≤ p ^ 3 + p ^ 3 + 2).trans hV)
  · have hh := two_graph_ranks_add_two_le_card_submodules (V := V) (p := p) (k := 2) (l := 3)
      (by decide) (by decide) (show 3 < d by omega)
    have hV : p ^ 6 + p ^ 6 + 2 ≤ Nat.card (Submodule (ZMod p) V) := by
      change p ^ (2 * (d - 2)) + p ^ (3 * (d - 3)) + 2 ≤ _ at hh
      simpa only [h, show 2 * (5 - 2) = 6 by decide, show 3 * (5 - 3) = 6 by decide] using hh
    have hp : p.Prime := Fact.out
    have hA' : Nat.card (Submodule (ZMod p) A) ≤ p ^ 2 + 1 :=
      (card_submodule_le_pow_add_one_of_finrank_le_two (by omega)).trans
        (Nat.add_le_add_right (Nat.pow_le_pow_right hp.pos (by omega)) 1)
    have hp23 : p ^ 2 + 1 ≤ p ^ 3 := by
      have h := Nat.mul_le_mul_left (p ^ 2) hp.two_le
      rw [← pow_succ] at h
      change p ^ 2 * 2 ≤ p ^ 3 at h
      have hpos := pow_pos hp.pos 2
      omega
    have hp3 : p ^ 3 + 1 ≤ 2 * p ^ 3 := by
      have hh := pow_pos hp.pos 3
      omega
    calc
      _ ≤ p ^ 3 * (2 * p ^ 3) := Nat.mul_le_mul (hA'.trans hp23) hp3
      _ = p ^ 6 + p ^ 6 := by ring
      _ ≤ _ := (Nat.le_add_right _ _).trans hV

set_option maxHeartbeats 1800000 in
/-- The projection fiber is bounded by the fixed-space subspace count
times the weighted count of the moving summand. -/
theorem split_projection_coordinate_sum_le_of_moving_weights {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (d : ℕ)
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        d) (c₀ : ℕ)
    (hzero : ∀ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      z.val.val.2.map (invariantSpan (ρ.comp J.subtype) L).mkQ ⊓
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker = ⊥ →
      splitCoordinateMultiplicity Y ρ L z.val ≤ c₀) :
    let M := invariantSpan (ρ.comp J.subtype) L
    let τ := saturatedProjectionAction ρ L J
    let A := linear_fixed_submodule ⊤ τ
    let W := (subgroup_average (⊤ : Subgroup J) τ).ker
    let I := {D : Submodule (ZMod p) (V ⧸ M) // D ≤ W ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}
    let _ : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
    let _ : Fintype I := Fintype.ofFinite _
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤
      Nat.card (Submodule (ZMod p) A) * ∑ D : I,
        (if D.val = ⊥ then c₀ else p ^ (d - Module.finrank (ZMod p) D.val)) := by
  classical
  let F := ZMod p
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let A := linear_fixed_submodule ⊤ τ
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let I := {D : Submodule F (V ⧸ M) // D ≤ W ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}
  let : Fintype I := Fintype.ofFinite _
  let : Fintype (Submodule F A) := Fintype.ofFinite _
  let D (z : T) := z.val.val.2
  let X (z : T) := (D z).map M.mkQ
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hD (z : T) (g : J) : ∀ v ∈ D z, σ g v ∈ D z := fun v hv =>
    z.val.property.2.2 g.val (z.property.symm ▸ g.property) v hv
  have hMD (z : T) : M ≤ D z := invariantSpan_le σ z.val.property.2.1 (hD z)
  have hX (z : T) := invariant_map_mkQ σ M (D z) (invariantSpan_invariant σ L) (hD z)
  let f (z : T) : Submodule F A × I :=
    ((X z).comap A.subtype, ⟨X z ⊓ W, inf_le_right, fun g v hv => ⟨hX z g v hv.1, by
      change subgroup_average (⊤ : Subgroup J) τ (τ g v) = 0
      rw [← subgroup_average_commutes, show subgroup_average (⊤ : Subgroup J) τ v = 0 from hv.2,
        map_zero]⟩⟩)
  have hsplit (z : T) : X z = (X z ⊓ A) ⊔ (X z ⊓ W) := by
    have hh := (invariant_submodule_eq_fixed_sup_moving (⊤ : Subgroup J) τ hr (X z)
      (fun g _ => hX z g)).1
    rwa [subgroup_average_range ⊤ τ hr] at hh
  have hf : Function.Injective f := by
    intro x y he
    have h₁ := congrArg (fun z : Submodule F A × I => z.1.map A.subtype) he
    change ((X x).comap A.subtype).map A.subtype = ((X y).comap A.subtype).map A.subtype at h₁
    rw [Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype] at h₁
    have h₂ : X x ⊓ W = X y ⊓ W := congrArg (fun z : Submodule F A × I => z.2.val) he
    have hfix : X x ⊓ A = X y ⊓ A := by simpa only [inf_comm] using h₁
    have hXY : X x = X y := (hsplit x).trans ((congrArg₂ (· ⊔ ·) hfix h₂).trans (hsplit y).symm)
    have hh := congrArg (fun U : Submodule F (V ⧸ M) => U.comap M.mkQ) hXY
    change ((D x).map M.mkQ).comap M.mkQ = ((D y).map M.mkQ).comap M.mkQ at hh
    rw [Submodule.comap_map_eq, Submodule.comap_map_eq, Submodule.ker_mkQ,
      sup_eq_left.mpr (hMD x), sup_eq_left.mpr (hMD y)] at hh
    exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm) hh))
  let w (U : I) := if U.val = ⊥ then c₀ else p ^ (d - Module.finrank F U.val)
  have hbound (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ w (f z).2 := by
    have hbounded : ∀ z' : SplitIntervalCoordinates Y ρ L, z'.val.1 = J →
        splitCoordinateMultiplicity Y ρ L z' ≤ p ^ (d -
          Module.finrank F (z'.val.2.map M.mkQ ⊓ W : Submodule F (V ⧸ M))) := by
      rintro ⟨⟨J', D'⟩, hp⟩ he
      change J' = J at he
      subst J'
      have hh := splitCoordinateMultiplicity_le_saturated_moving_codim_power hG hc Y ρ L
        (⟨(J, D'), hp⟩ : SplitIntervalCoordinates Y ρ L)
      change _ ≤ p ^ (Module.finrank F W - _) at hh
      rwa [hw] at hh
    by_cases hz : (f z).2.val = ⊥
    · exact (hzero z hz).trans_eq (if_pos hz).symm
    · exact (hbounded z.val z.property).trans_eq (if_neg hz).symm
  calc
    _ ≤ ∑ z : T, w (f z).2 := Finset.sum_le_sum (fun z _ => hbound z)
    _ = ∑ z ∈ Finset.univ.image f, w z.2 := by rw [Finset.sum_image hf.injOn]
    _ ≤ ∑ z : Submodule F A × I, w z.2 := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = Nat.card (Submodule F A) * ∑ z : I, w z := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_id]

set_option maxHeartbeats 1800000 in
/-- The two-block projection fiber is bounded by the fixed-space subspace
count times the weighted count of the moving summand. -/
theorem split_projection_coordinate_sum_le_of_two_moving_blocks_of_middle_count {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (hm : 0 < orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        2 * orderOf (p : ZMod q)) (c₀ n : ℕ)
    (hzero : ∀ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      z.val.val.2.map (invariantSpan (ρ.comp J.subtype) L).mkQ ⊓
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker = ⊥ →
      splitCoordinateMultiplicity Y ρ L z.val ≤ c₀)
    (hn : let M := invariantSpan (ρ.comp J.subtype) L
      let τ := saturatedProjectionAction ρ L J
      Nat.card {D : Submodule (ZMod p) (V ⧸ M) //
        D ≤ (subgroup_average (⊤ : Subgroup J) τ).ker ∧
          Module.finrank (ZMod p) D = orderOf (p : ZMod q) ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D} ≤ n) :
    let m := orderOf (p : ZMod q)
    let A := linear_fixed_submodule ⊤ (saturatedProjectionAction ρ L J)
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤
      Nat.card (Submodule (ZMod p) A) * (c₀ + 1 + n * p ^ m) := by
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype {D : Submodule (ZMod p) (V ⧸ M) // D ≤ W ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D} :=
    Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  exact (split_projection_coordinate_sum_le_of_moving_weights hG hc Y ρ L J _ hw c₀ hzero).trans
    (Nat.mul_le_mul_left _ (sum_two_block_weights_le_of_middle_count (hG.to_subgroup J) τ hr hm hw c₀ n hn))

theorem split_projection_coordinate_sum_le_of_two_moving_blocks_of_zero_bound {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (hm : 0 < orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        2 * orderOf (p : ZMod q)) (c₀ : ℕ)
    (hzero : ∀ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      z.val.val.2.map (invariantSpan (ρ.comp J.subtype) L).mkQ ⊓
        (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker = ⊥ →
      splitCoordinateMultiplicity Y ρ L z.val ≤ c₀) :
    let m := orderOf (p : ZMod q)
    let A := linear_fixed_submodule ⊤ (saturatedProjectionAction ρ L J)
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤
      Nat.card (Submodule (ZMod p) A) * (c₀ + 1 + (p ^ m + 1) * p ^ m) := by
  let τ := saturatedProjectionAction ρ L J
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  let M := invariantSpan (ρ.comp J.subtype) L
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  exact split_projection_coordinate_sum_le_of_two_moving_blocks_of_middle_count hG hc Y ρ L J
    hm hw c₀ _ hzero (card_invariant_finrank_order_le_two_block_averaging_kernel (hG.to_subgroup J) τ hr hm hw)

theorem split_projection_coordinate_sum_le_of_two_moving_blocks {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (hm : 0 < orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        2 * orderOf (p : ZMod q)) :
    let m := orderOf (p : ZMod q)
    let A := linear_fixed_submodule ⊤ (saturatedProjectionAction ρ L J)
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤
      Nat.card (Submodule (ZMod p) A) * (p ^ (2 * m) + 1 + (p ^ m + 1) * p ^ m) := by
  refine split_projection_coordinate_sum_le_of_two_moving_blocks_of_zero_bound hG hc Y ρ L J
    hm hw (p ^ (2 * orderOf (p : ZMod q))) (fun z _ => ?_)
  have hbounded : ∀ z' : SplitIntervalCoordinates Y ρ L, z'.val.1 = J →
      splitCoordinateMultiplicity Y ρ L z' ≤ p ^ (2 * orderOf (p : ZMod q)) := by
    rintro ⟨⟨J', D'⟩, hp⟩ he
    change J' = J at he
    subst J'
    have hh := splitCoordinateMultiplicity_le_saturated_moving_power hG hc Y ρ L
      (⟨(J, D'), hp⟩ : SplitIntervalCoordinates Y ρ L)
    change _ ≤ p ^ Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup J)
      (saturatedProjectionAction ρ L J)).ker at hh
    rwa [hw] at hh
  exact hbounded z.val z.property

/-- For at least three dimensions per moving block, graph subspaces
of the middle rank absorb the entire weighted two-block count. -/
theorem two_block_weight_le_card_submodules {V : Type*}
    [AddCommGroup V] [Finite V] {p m : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hm : 3 ≤ m) (hd : Module.finrank (ZMod p) V = 2 * m) :
    p ^ (2 * m) + 1 + (p ^ m + 1) * p ^ m ≤ Nat.card (Submodule (ZMod p) V) := by
  let hp : p.Prime := Fact.out
  have h₀ : m ≤ Module.finrank (ZMod p) V := by omega
  have hgraph := prime_pow_mul_le_card_submodules_finrank h₀
  rw [hd, show 2 * m - m = m by omega] at hgraph
  have hpow : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
  have hmul : 2 * m + 2 ≤ m * m := by
    have hh := Nat.mul_le_mul_right m hm
    omega
  have h₁ : 2 ≤ p ^ m := (Nat.pow_le_pow_right hp.pos (show 1 ≤ m by omega)).trans'
    (by simpa only [pow_one] using hp.two_le)
  have h₂ : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
  calc
    _ ≤ 4 * p ^ (2 * m) := by rw [hpow]; nlinarith
    _ ≤ p ^ (2 * m + 2) := by
      rw [pow_add, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ h₂
    _ ≤ p ^ (m * m) := Nat.pow_le_pow_right hp.pos hmul
    _ ≤ _ := hgraph.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- For block dimension at least three, the full coefficient quotient
has enough subspaces to absorb any two-block projection fiber. -/
theorem split_projection_coordinate_sum_le_submodules_of_two_moving_blocks {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (hm : 3 ≤ orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        2 * orderOf (p : ZMod q)) :
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤ Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  refine (split_projection_coordinate_sum_le_of_two_moving_blocks hG hc Y ρ L J (by omega) hw).trans ?_
  have hcard := two_block_weight_le_card_submodules (V := W) hm hw
  refine (card_submodule_mul_le_of_isCompl_of_bound
    (isCompl_fixed_averaging_kernel (⊤ : Subgroup J) τ hr) hcard).trans ?_
  let f := L.mapQ M LinearMap.id (le_invariantSpan (ρ.comp J.subtype) L)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨v, rfl⟩ := M.mkQ_surjective x
    exact ⟨L.mkQ v, rfl⟩
  exact Nat.card_le_card_of_injective (Submodule.comap f) (Submodule.comap_injective_of_surjective hf)

set_option maxHeartbeats 1800000 in
/-- The active projection count factors into a fixed-space subspace
choice and a moving-block choice. -/
theorem split_one_block_projection_coordinate_sum_le {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (J : Subgroup G) [Fintype (⊤ : Subgroup J)]
    (hm : 0 < orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        orderOf (p : ZMod q))
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}] :
    let A := linear_fixed_submodule ⊤ (saturatedProjectionAction ρ L J)
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤
      Nat.card (Submodule (ZMod p) A) * (p ^ orderOf (p : ZMod q) + 1) := by
  classical
  let F := ZMod p
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let A := linear_fixed_submodule ⊤ τ
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let D (z : T) := z.val.val.2
  let X (z : T) := (D z).map M.mkQ
  let t (z : T) : Submodule F A × Bool := ((X z).comap A.subtype, decide (W ≤ X z))
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hw₂ : Module.finrank F W < 2 * orderOf (p : ZMod q) := by
    change Module.finrank F W = _ at hw
    omega
  have hD (z : T) (g : J) : ∀ v ∈ D z, σ g v ∈ D z := fun v hv =>
    z.val.property.2.2 g.val (z.property.symm ▸ g.property) v hv
  have hMD (z : T) : M ≤ D z := invariantSpan_le σ z.val.property.2.1 (hD z)
  have hform (z : T) :
      (W ≤ X z → X z = (X z ⊓ A) ⊔ W) ∧ (¬ W ≤ X z → X z = X z ⊓ A) := by
    have h := invariant_submodule_eq_fixed_or_sup_moving_of_small_kernel (hG.to_subgroup J) τ hr hw₂
      (X z) (invariant_map_mkQ σ M (D z) (invariantSpan_invariant σ L) (hD z))
    constructor
    · intro hwz
      rcases h with hf | hm
      · exact (sup_eq_left.mpr hwz).symm.trans (congrArg (· ⊔ W) hf)
      · exact hm
    · intro hwz
      rcases h with hf | hm
      · exact hf
      · exact (hwz (hm.symm ▸ le_sup_right)).elim
  have ht : Function.Injective t := by
    intro x y he
    have ha := congrArg Prod.fst he
    have hb := congrArg Prod.snd he
    change (X x).comap A.subtype = (X y).comap A.subtype at ha
    change decide (W ≤ X x) = decide (W ≤ X y) at hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq] at hb
    have hfix : X x ⊓ A = X y ⊓ A := by
      have hh := congrArg (fun U : Submodule F A => U.map A.subtype) ha
      rw [Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype] at hh
      simpa only [inf_comm] using hh
    have hX : X x = X y := by
      by_cases hx : W ≤ X x
      · rw [(hform x).1 hx, (hform y).1 (hb.mp hx), hfix]
      · rw [(hform x).2 hx, (hform y).2 (fun hy => hx (hb.mpr hy)), hfix]
    have hker := congrArg (fun U : Submodule F (V ⧸ M) => U.comap M.mkQ) hX
    change ((D x).map M.mkQ).comap M.mkQ = ((D y).map M.mkQ).comap M.mkQ at hker
    rw [Submodule.comap_map_eq, Submodule.comap_map_eq, Submodule.ker_mkQ,
      sup_eq_left.mpr (hMD x), sup_eq_left.mpr (hMD y)] at hker
    exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm) hker))
  let w (b : Bool) : ℕ := if b then 1 else p ^ orderOf (p : ZMod q)
  have hb (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ w (t z).2 := by
    have hwt (h : W ≤ X z) : splitCoordinateMultiplicity Y ρ L z.val = 1 := by
      have hh := (quotient_action_eq_one_iff_saturated_moving_le σ hr M (D z) (hMD z)
        (invariantSpan_invariant σ L) (hD z)).mpr h
      apply splitCoordinateMultiplicity_eq_one_of_quotient_action_eq_one
      apply (quotient_action_eq_one_iff_sub_mem (ρ.comp z.val.val.1.subtype) (D z) _).mpr
      intro g v
      let g' : J := ⟨g.val, Eq.mp (congrArg (fun U : Subgroup G => g.val ∈ U) z.property) g.property⟩
      exact (quotient_action_eq_one_iff_sub_mem σ (D z) (hD z)).mp hh g' v
    by_cases h : W ≤ X z
    · have ht' : (t z).2 = true := (Bool.decide_iff _).mpr h
      rw [ht', hwt h]
      exact le_rfl
    · have ht' : (t z).2 = false := (Bool.decide_false_iff _).mpr h
      rw [ht']
      change splitCoordinateMultiplicity Y ρ L z.val ≤ p ^ orderOf (p : ZMod q)
      have hh : ∀ z' : SplitIntervalCoordinates Y ρ L, z'.val.1 = J →
          splitCoordinateMultiplicity Y ρ L z' ≤ p ^ orderOf (p : ZMod q) := by
        rintro ⟨⟨J', D'⟩, hp⟩ hz'
        change J' = J at hz'
        subst J'
        let z' : SplitIntervalCoordinates Y ρ L := ⟨(J, D'), hp⟩
        exact (splitCoordinateMultiplicity_le_saturated_moving_power hG hc Y ρ L z').trans
          (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hw.le)
      exact hh z.val z.property
  let : Fintype (Submodule F A) := Fintype.ofFinite _
  change (∑ z : T, splitCoordinateMultiplicity Y ρ L z.val) ≤
    Nat.card (Submodule F A) * (p ^ orderOf (p : ZMod q) + 1)
  calc
    _ ≤ ∑ z : T, w (t z).2 := Finset.sum_le_sum (fun z _ => hb z)
    _ = ∑ x ∈ Finset.univ.image t, w x.2 := by rw [Finset.sum_image ht.injOn]
    _ ≤ ∑ x : Submodule F A × Bool, w x.2 := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Nat.card_eq_fintype_card]
      simp [w, Nat.add_comm]

theorem split_one_block_projection_coordinate_sum_le_of_capacity {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (J : Subgroup G) [Fintype (⊤ : Subgroup J)]
    (hm : 0 < orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        orderOf (p : ZMod q))
    (hsize : p ^ orderOf (p : ZMod q) + 1 ≤
        Nat.card (Submodule (ZMod p) (Fin (orderOf (p : ZMod q)) → ZMod p)) ∨
      (2 ≤ orderOf (p : ZMod q) ∧ orderOf (p : ZMod q) < Module.finrank (ZMod p) (V ⧸ L) ∧
        Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q)) ∨
      (orderOf (p : ZMod q) = 3 ∧ 6 ≤ Module.finrank (ZMod p) (V ⧸ L) ∧
        Module.finrank (ZMod p) (V ⧸ L) < 9 ∧ 5 ≤ p) ∨
      (orderOf (p : ZMod q) = 2 ∧ Module.finrank (ZMod p) (V ⧸ L) = 5 ∧ 3 ≤ p) ∨
      (orderOf (p : ZMod q) = 2 ∧ Module.finrank (ZMod p) (V ⧸ L) = 4))
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}] :
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤ Nat.card (Submodule (ZMod p) (V ⧸ L)):= by
  let F := ZMod p
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let A := linear_fixed_submodule ⊤ τ
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  have hl : L ≤ M := le_invariantSpan σ L
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hc' := isCompl_fixed_averaging_kernel (⊤ : Subgroup J) τ hr
  have hsum := split_one_block_projection_coordinate_sum_le hG hc Y ρ L J hm hw
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hcap : Nat.card (Submodule F A) * (p ^ orderOf (p : ZMod q) + 1) ≤ Nat.card (Submodule F (V ⧸ L)) := by
    rcases hsize with hcount | ⟨hm₂, hpos, hd⟩ | ⟨h₃, h₆, h₉, hp⟩ | ⟨h₂, h₅, hp⟩ | ⟨h₂, h₄⟩
    · let E := Fin (orderOf (p : ZMod q)) → F
      have hE : Module.finrank F E = Module.finrank F W := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hw]
      let e : E ≃ₗ[F] W := LinearEquiv.ofFinrankEq _ _ hE
      have he := Nat.card_congr (Submodule.orderIsoMapComap e).toEquiv
      have hsmall : Nat.card (Submodule F A) * (p ^ orderOf (p : ZMod q) + 1) ≤
          Nat.card (Submodule F (V ⧸ M)) := by
        rw [← hw]
        apply card_submodule_mul_pow_add_one_le_of_isCompl_of_bound hc'
        rw [hw]
        exact hcount.trans_eq he
      let f := L.mapQ M LinearMap.id hl
      have hf : Function.Surjective f := by
        intro v
        obtain ⟨x, rfl⟩ := M.mkQ_surjective v
        exact ⟨L.mkQ x, rfl⟩
      exact hsmall.trans (Nat.card_le_card_of_injective (Submodule.comap f)
        (Submodule.comap_injective_of_surjective hf))
    · by_cases hfour : 4 ≤ orderOf (p : ZMod q)
      · have hsmall : Nat.card (Submodule F A) * (p ^ orderOf (p : ZMod q) + 1) ≤
            Nat.card (Submodule F (V ⧸ M)) := by
          rw [← hw]
          exact card_submodule_mul_pow_add_one_le_of_isCompl hc' (hw.symm ▸ hfour)
        let f := L.mapQ M LinearMap.id hl
        have hf : Function.Surjective f := by
          intro v
          obtain ⟨x, rfl⟩ := M.mkQ_surjective v
          exact ⟨L.mkQ x, rfl⟩
        exact hsmall.trans (Nat.card_le_card_of_injective (Submodule.comap f)
          (Submodule.comap_injective_of_surjective hf))
      · have hh := Submodule.finrank_add_eq_of_isCompl hc'
        change Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) at hh
        rw [hw] at hh
        exact card_submodule_mul_pow_add_one_le_of_small_moving_and_padding hm₂
          (by omega) hpos hd (hh.trans_le (finrank_quotient_le_of_le hl))
    · have hh := Submodule.finrank_add_eq_of_isCompl hc'
      change Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) at hh
      rw [hw, h₃] at hh
      rw [h₃]
      exact card_submodule_mul_pow_three_add_one_le_of_padding hp h₆ h₉
        (hh.trans_le (finrank_quotient_le_of_le hl))
    · have hh := Submodule.finrank_add_eq_of_isCompl hc'
      change Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) at hh
      rw [hw, h₂] at hh
      have ha := hh.trans_le (finrank_quotient_le_of_le hl)
      change Module.finrank F (V ⧸ L) = 5 at h₅
      rw [h₂]
      have ha₃ : Module.finrank F A ≤ 3 := by omega
      exact card_submodule_mul_pow_two_add_one_le_of_five hp h₅ ha₃
    · have hh := Submodule.finrank_add_eq_of_isCompl hc'
      change Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) at hh
      rw [hw, h₂] at hh
      have ha := hh.trans_le (finrank_quotient_le_of_le hl)
      change Module.finrank F (V ⧸ L) = 4 at h₄
      rw [h₂]
      have ha₂ : Module.finrank F A ≤ 2 := by omega
      exact card_submodule_mul_pow_two_add_one_le_of_four h₄ ha₂
  exact hsum.trans hcap

theorem split_active_projection_coordinate_sum_le_of_capacity {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hsize : p ^ orderOf (p : ZMod q) + 1 ≤
        Nat.card (Submodule (ZMod p) (Fin (orderOf (p : ZMod q)) → ZMod p)) ∨
      (2 ≤ orderOf (p : ZMod q) ∧ orderOf (p : ZMod q) < Module.finrank (ZMod p) (V ⧸ L)))
    (J : Subgroup G) (hJ : saturatedProjectionAction ρ L J ≠ 1)
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}] :
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤ Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hw := finrank_averaging_kernel_eq_order_of_lt_two_order (hG.to_subgroup J) τ hr
    ((finrank_quotient_le_of_le (le_invariantSpan _ L)).trans_lt hd) hJ
  exact split_one_block_projection_coordinate_sum_le_of_capacity hG hc Y ρ L J (by omega) hw
    (hsize.imp id (fun h => Or.inl ⟨h.1, h.2, hd⟩))

/-- Count a single projection fiber by summing the multiplicity over
the invariant kernel coordinates at that projection. -/
theorem split_projection_fiber_card_eq_coordinate_sum {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a) (J : Subgroup G)
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}] :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} =
      ∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}, splitCoordinateMultiplicity Y ρ L z.val := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let C := SplitIntervalCoordinates Y ρ L
  let f := splitIntervalCoordinates Y ρ L hL
  let S := {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J}
  let T := {z : C // z.val.1 = J}
  let g (K : S) : T := ⟨f K.val, K.property⟩
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hm (z : T) : Nat.card {K // g K = z} = splitCoordinateMultiplicity Y ρ L z.val := by
    let e : {K // g K = z} ≃ {K // f K = z.val} :=
      { toFun := fun K => ⟨K.val.val, congrArg Subtype.val K.property⟩
        invFun := fun K => ⟨⟨K.val, by
          exact (congrArg (fun z : C => z.val.1) K.property).trans z.property⟩,
          Subtype.ext K.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    exact card_splitIntervalCoordinates_fiber Y ρ L hL z.val
      (relIndex_cast_ne_zero_of_coprime_prime_power Y hi hc _ z.val.property.1)
  change Nat.card S = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
  exact Finset.sum_congr rfl fun z _ => hm z

/-- At a projection with trivial saturated action, each fiber has
multiplicity one and its kernel coordinate is a coefficient subspace. -/
theorem split_projection_coordinate_sum_le_of_unit_multiplicity {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (J : Subgroup G)
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (ho : ∀ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val = 1) :
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤ Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  let j (z : T) := z.val.val.2.map L.mkQ
  have hj : Function.Injective j := by
    intro x y he
    have hh := congrArg (fun D : Submodule F (V ⧸ L) => D.comap L.mkQ) he
    change (x.val.val.2.map L.mkQ).comap L.mkQ = (y.val.val.2.map L.mkQ).comap L.mkQ at hh
    rw [Submodule.comap_map_eq, Submodule.comap_map_eq, Submodule.ker_mkQ,
      sup_eq_left.mpr x.val.property.2.1, sup_eq_left.mpr y.val.property.2.1] at hh
    exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm) hh))
  simp only [ho, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Nat.cast_id]
  exact (Nat.card_eq_fintype_card (α := T)).symm.trans_le (Nat.card_le_card_of_injective j hj)

theorem split_inactive_projection_coordinate_sum_le {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (J : Subgroup G) (hJ : saturatedProjectionAction ρ L J = 1)
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}] :
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤ Nat.card (Submodule (ZMod p) (V ⧸ L)) :=
  split_projection_coordinate_sum_le_of_unit_multiplicity Y ρ L J (fun z =>
    splitCoordinateMultiplicity_eq_one_of_quotient_action_eq_one _ _ _ _
      (coordinate_action_eq_one_of_saturated_eq_one Y ρ L z.val (z.property.symm ▸ hJ)))

theorem split_projection_fiber_card_le_of_lt_two_order_of_capacity {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hsize : p ^ orderOf (p : ZMod q) + 1 ≤
        Nat.card (Submodule (ZMod p) (Fin (orderOf (p : ZMod q)) → ZMod p)) ∨
      (2 ≤ orderOf (p : ZMod q) ∧ orderOf (p : ZMod q) < Module.finrank (ZMod p) (V ⧸ L)))
    (J : Subgroup G) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  classical
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
  by_cases hJ : saturatedProjectionAction ρ L J = 1
  · exact split_inactive_projection_coordinate_sum_le Y ρ L J hJ
  · exact split_active_projection_coordinate_sum_le_of_capacity hG hc Y ρ L hd hsize J hJ

set_option maxHeartbeats 1300000 in
/-- A total bounded by the central coefficient weight times the projection
count admits the direct-product comparison at the exact index. -/
theorem split_prime_power_total_comparison_of_count_bound {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hs : let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      Nat.card {K : Subgroup E // B ≤ K} ≤
        Nat.card {J : Subgroup G // Y ≤ J} * Nat.card (Submodule (ZMod p) (V ⧸ L))) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let Q := V ⧸ L
  let T := Multiplicative (Fin a → ZMod q)
  let D := Multiplicative Q × T
  let I := {J : Subgroup G // Y ≤ J}
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have hT : Nat.card T = q ^ a := by
    change Nat.card (Fin a → ZMod q) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card]
  refine ⟨?_, ?_⟩
  · have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
      ext x
      simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
    change Nat.card D = B.index
    rw [Nat.card_prod]
    change Nat.card Q * Nat.card T = B.index
    rw [hQ, hT, ← Subgroup.relIndex_top_right,
      splitSubgroup_relIndex ρ B ⊤ le_top, splitCoordinateSubgroup_kernelIntersection,
      splitCoordinateSubgroup_map_right,
      Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
      Subgroup.relIndex_top_right, hi, htop, finrank_top]
  · obtain ⟨e, _⟩ := prime_power_interval_rank_embedding Y hi
    let c : Submodule F Q ≃ Subgroup (Multiplicative Q) :=
      (AddSubgroup.toZModSubmodule p).symm.toEquiv.trans AddSubgroup.toSubgroup.toEquiv
    let g (x : I × Submodule F Q) : Subgroup D := (c x.2).prod (e x.1)
    have hg : Function.Injective g := by
      intro x y he
      have h₁ : e x.1 = e y.1 := by
        ext t
        have hxy : ((1 : Multiplicative Q), t) ∈ g x ↔ ((1 : Multiplicative Q), t) ∈ g y := by rw [he]
        change (1 ∈ c x.2 ∧ t ∈ e x.1) ↔ (1 ∈ c y.2 ∧ t ∈ e y.1) at hxy
        simpa only [Subgroup.one_mem, true_and] using hxy
      have h₂ : c x.2 = c y.2 := by
        ext q
        have hxy : (q, (1 : T)) ∈ g x ↔ (q, (1 : T)) ∈ g y := by rw [he]
        change (q ∈ c x.2 ∧ 1 ∈ e x.1) ↔ (q ∈ c y.2 ∧ 1 ∈ e y.1) at hxy
        simpa only [Subgroup.one_mem, and_true] using hxy
      exact Prod.ext (e.injective h₁) (c.injective h₂)
    exact hs.trans ((Nat.card_prod I (Submodule F Q)).symm.trans_le (Nat.card_le_card_of_injective g hg))

set_option maxHeartbeats 1300000 in
/-- If all projection fibers fit in the coefficient subspace count,
the direct-product model bounds the total count at the exact index. -/
theorem split_prime_power_total_comparison_of_projection_bounds {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hbound : ∀ J : Subgroup G,
      let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        Nat.card (Submodule (ZMod p) (V ⧸ L))) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  apply split_prime_power_total_comparison_of_count_bound Y ρ L hL hi
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let Q := V ⧸ L
  let S := {K : Subgroup E // B ≤ K}
  let I := {J : Subgroup G // Y ≤ J}
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype I := Fintype.ofFinite _
  let f (K : S) : I := ⟨K.val.map SemidirectProduct.rightHom, (splitIntervalCoordinates Y ρ L hL K).property.1⟩
  have hb (J : I) : Nat.card {K // f K = J} ≤ Nat.card (Submodule F Q) := by
    let e : {K // f K = J} ≃ {K : S // K.val.map SemidirectProduct.rightHom = J.val} :=
      Equiv.subtypeEquivRight (fun K => ⟨fun h => congrArg Subtype.val h,
        fun h => Subtype.ext (show (f K).val = J.val from h)⟩)
    rw [Nat.card_congr e]
    exact hbound J.val
  have hs : Nat.card S ≤ Nat.card I * Nat.card (Submodule F Q) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
    calc
      _ ≤ ∑ _ : I, Nat.card (Submodule F Q) := Finset.sum_le_sum (fun j _ => hb j)
      _ = _ := by simp
  exact hs

theorem split_prime_power_total_comparison_of_lt_two_order_of_capacity {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hsize : p ^ orderOf (p : ZMod q) + 1 ≤
        Nat.card (Submodule (ZMod p) (Fin (orderOf (p : ZMod q)) → ZMod p)) ∨
      (2 ≤ orderOf (p : ZMod q) ∧ orderOf (p : ZMod q) < Module.finrank (ZMod p) (V ⧸ L))) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) :=
  split_prime_power_total_comparison_of_projection_bounds Y ρ L hL hi
    (split_projection_fiber_card_le_of_lt_two_order_of_capacity hG hc Y ρ L hL hi hd hsize)

/-- Lift the first-active-range total-count comparison through Sylow restriction. -/
theorem coprime_prime_power_total_comparison_of_lt_two_order_of_capacity {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hsize :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      p ^ orderOf (p : ZMod q) + 1 ≤
        Nat.card (Submodule (ZMod p) (Fin (orderOf (p : ZMod q)) → ZMod p)) ∨
      (2 ≤ orderOf (p : ZMod q) ∧ orderOf (p : ZMod q) < Module.finrank (ZMod p) (V ⧸ L))) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let P : Sylow q G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨hcard, hcount⟩ := split_prime_power_total_comparison_of_lt_two_order_of_capacity
    P.isPGroup' hc Y ρ L hL hy hd hsize
  exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance,
    hcard.trans hidx, (Nat.card_le_card_of_injective e e.injective).trans hcount⟩


/-- For moving dimension at least four, every projection fiber fits in
the subspaces of the relative coefficient quotient. -/
theorem split_projection_fiber_card_le_of_lt_two_order {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hfour : 4 ≤ orderOf (p : ZMod q)) (J : Subgroup G) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) :=
  split_projection_fiber_card_le_of_lt_two_order_of_capacity hG hc Y ρ L hL hi hd (Or.inl (by
      have hE : Module.finrank (ZMod p) (Fin (orderOf (p : ZMod q)) → ZMod p) =
          orderOf (p : ZMod q) := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have h := prime_pow_finrank_add_one_le_card_submodules (hE.symm ▸ hfour)
      rw [hE] at h
      exact h)) J

/-- Elementary comparison in the first active range for moving dimension at least four. -/
theorem split_prime_power_total_comparison_of_lt_two_order {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hfour : 4 ≤ orderOf (p : ZMod q)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) :=
  split_prime_power_total_comparison_of_lt_two_order_of_capacity hG hc Y ρ L hL hi hd (Or.inl (by
      have hE : Module.finrank (ZMod p) (Fin (orderOf (p : ZMod q)) → ZMod p) =
          orderOf (p : ZMod q) := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have h := prime_pow_finrank_add_one_le_card_submodules (hE.symm ▸ hfour)
      rw [hE] at h
      exact h))

/-- Sylow lift of the elementary comparison when the moving dimension is at least four. -/
theorem coprime_prime_power_total_comparison_of_lt_two_order {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q))
    (hfour : 4 ≤ orderOf (p : ZMod q)) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) :=
  coprime_prime_power_total_comparison_of_lt_two_order_of_capacity S B hi hc hd (Or.inl (by
      have hE : Module.finrank (ZMod p) (Fin (orderOf (p : ZMod q)) → ZMod p) =
          orderOf (p : ZMod q) := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have h := prime_pow_finrank_add_one_le_card_submodules (hE.symm ▸ hfour)
      rw [hE] at h
      exact h))

set_option maxHeartbeats 1800000 in
/-- Each projection fiber is bounded by the number of subspaces in
the relative coefficient quotient at the first active dimension at least four. -/
theorem split_projection_fiber_card_le_at_exact_degree {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = orderOf (p : ZMod q))
    (hfour : 4 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (J : Subgroup G) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  have hm : 4 ≤ orderOf (p : ZMod q) := hd ▸ hfour
  exact split_projection_fiber_card_le_of_lt_two_order hG hc Y ρ L hL hi (by omega) hm J

set_option maxHeartbeats 1300000 in
/-- At the first active dimension at least four, the exact-order
elementary direct product dominates the total subgroup count. -/
theorem split_prime_power_total_comparison_at_exact_degree {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = orderOf (p : ZMod q))
    (hfour : 4 ≤ Module.finrank (ZMod p) (V ⧸ L)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  have hm : 4 ≤ orderOf (p : ZMod q) := hd ▸ hfour
  exact split_prime_power_total_comparison_of_lt_two_order hG hc Y ρ L hL hi (by omega) hm

/-- Lift the exact-degree total-count comparison through Sylow restriction. -/
theorem coprime_prime_power_total_comparison_at_exact_degree {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = orderOf (p : ZMod q))
    (hfour : 4 ≤ orderOf (p : ZMod q)) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  exact coprime_prime_power_total_comparison_of_lt_two_order S B hi hc (by
    dsimp only at hd ⊢
    omega) hfour

/-- The subspaces of one positive nonfull rank are disjoint from the
zero and full subspaces. -/
theorem card_submodules_finrank_add_two_le {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {k : ℕ} (hk : 0 < k) (ht : k < Module.finrank (ZMod p) V) :
    Nat.card {U : Submodule (ZMod p) V // Module.finrank (ZMod p) U = k} + 2 ≤
      Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let S := {U : Submodule F V // Module.finrank F U = k}
  let f : S ⊕ Bool → Submodule F V := Sum.elim Subtype.val (fun b => if b then ⊤ else ⊥)
  have he (z : S ⊕ Bool) : Module.finrank F (f z) =
      z.elim (fun _ => k) (fun b => if b then Module.finrank F V else 0) := by
    rcases z with z | b
    · exact z.property
    · cases b
      · exact finrank_bot F V
      · exact finrank_top F V
  have hf : Function.Injective f := by
    intro x y h
    have hh := (he x).symm.trans ((congrArg (fun U : Submodule F V => Module.finrank F U) h).trans (he y))
    have ht' : k < Module.finrank F V := ht
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl (Subtype.ext h)
    · cases y <;> dsimp at hh <;> omega
    · cases x <;> dsimp at hh <;> omega
    · cases x <;> cases y <;> dsimp at hh <;> first | rfl | omega
  have h := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h

/-- Subspace size over a prime field determines and is determined by its rank. -/
theorem card_subspaces_pow_eq_card_finrank {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (k : ℕ) :
    Nat.card (Subspaces (ZMod p) V (p ^ k)) =
      Nat.card {U : Submodule (ZMod p) V // Module.finrank (ZMod p) U = k} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro U
  let : Fintype U := Fintype.ofFinite _
  change Nat.card U = p ^ k ↔ Module.finrank (ZMod p) U = k
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt).eq_iff

/-- The projective line has at least the field size plus one points. -/
theorem prime_add_one_le_card_lines_in_plane {p : ℕ} [Fact p.Prime] :
    p + 1 ≤ Nat.card (Subspaces (ZMod p) (ZMod p × ZMod p) (p ^ 1)) := by
  let F := ZMod p
  have h₀ : 1 ≤ Nat.card (Subspaces F F (p ^ 0)) := by
    let : Nonempty (Subspaces F F (p ^ 0)) := ⟨⟨⊥, Nat.card_unique⟩⟩
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.card_pos (α := Subspaces F F (p ^ 0))))
  have h₁ : 1 ≤ Nat.card (Subspaces F F (p ^ 1)) := by
    have ht : Nat.card (⊤ : Submodule F F) = p ^ 1 := by
      rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card, pow_one]
    let : Nonempty (Subspaces F F (p ^ 1)) := ⟨⟨⊤, ht⟩⟩
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.card_pos (α := Subspaces F F (p ^ 1))))
  have hline := (Nat.add_le_add (Nat.mul_le_mul_right (p ^ 1) h₁) h₀).trans
    (elementary_successor_rank_lower (p := p) 0 F)
  simpa only [zero_add, one_mul, pow_one] using hline

/-- The elementary plane has at least the field size plus three subspaces. -/
theorem prime_add_three_le_card_submodules_finrank_two {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = 2) :
    p + 3 ≤ Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  have hF : Module.finrank F F = 1 := Module.finrank_self F
  have hP : Module.finrank F (F × F) = Module.finrank F V := by
    rw [Module.finrank_prod, hF, hd]
  let e : (F × F) ≃ₗ[F] V := LinearEquiv.ofFinrankEq _ _ hP
  let c : Submodule F (F × F) ≃ Submodule F V := (Submodule.orderIsoMapComap e).toEquiv
  have hce (k : ℕ) :
      Nat.card {U : Submodule F (F × F) // Module.finrank F U = k} =
        Nat.card {U : Submodule F V // Module.finrank F U = k} :=
    Nat.card_congr (c.subtypeEquiv (fun U => by
      change Module.finrank F U = k ↔ Module.finrank F (U.map e.toLinearMap) = k
      rw [LinearEquiv.finrank_map_eq]))
  have hline := prime_add_one_le_card_lines_in_plane (p := p)
  rw [card_subspaces_pow_eq_card_finrank, hce 1] at hline
  exact (Nat.add_le_add_right hline 2).trans (card_submodules_finrank_add_two_le (by decide)
    (show 1 < Module.finrank F V by rw [hd]; decide))

/-- In dimension three, the line and plane counts each contribute at
least the projective plane point count. -/
theorem projective_plane_le_card_lines_and_planes_finrank_three {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = 3) :
    (p ^ 2 + p + 1 ≤ Nat.card {U : Submodule (ZMod p) V // Module.finrank (ZMod p) U = 1}) ∧
      (p ^ 2 + p + 1 ≤ Nat.card {U : Submodule (ZMod p) V // Module.finrank (ZMod p) U = 2}) := by
  let F := ZMod p
  let W := F × F
  have hW : Module.finrank F W = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  have hP : Module.finrank F (W × F) = Module.finrank F V := by
    rw [Module.finrank_prod, hW, Module.finrank_self, hd]
  let e : (W × F) ≃ₗ[F] V := LinearEquiv.ofFinrankEq _ _ hP
  let c : Submodule F (W × F) ≃ Submodule F V := (Submodule.orderIsoMapComap e).toEquiv
  have hce (k : ℕ) :
      Nat.card {U : Submodule F (W × F) // Module.finrank F U = k} =
        Nat.card {U : Submodule F V // Module.finrank F U = k} :=
    Nat.card_congr (c.subtypeEquiv (fun U => by
      change Module.finrank F U = k ↔ Module.finrank F (U.map e.toLinearMap) = k
      rw [LinearEquiv.finrank_map_eq]))
  have h₀ : 1 ≤ Nat.card (Subspaces F W (p ^ 0)) := by
    let : Nonempty (Subspaces F W (p ^ 0)) := ⟨⟨⊥, Nat.card_unique⟩⟩
    exact Nat.card_pos
  have h₁ : p + 1 ≤ Nat.card (Subspaces F W (p ^ 1)) := prime_add_one_le_card_lines_in_plane
  have h₂ : 1 ≤ Nat.card (Subspaces F W (p ^ 2)) := by
    have ht : Nat.card (⊤ : Submodule F W) = p ^ 2 := by
      rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_eq_fintype_card,
        Module.card_eq_pow_finrank (K := F), ZMod.card, hW]
    let : Nonempty (Subspaces F W (p ^ 2)) := ⟨⟨⊤, ht⟩⟩
    exact Nat.card_pos
  have hline := (Nat.add_le_add (Nat.mul_le_mul_right (p ^ 1) h₁) h₀).trans
    (elementary_successor_rank_lower (p := p) 0 W)
  have hplane := (Nat.add_le_add (Nat.mul_le_mul_right (p ^ 2) h₂) h₁).trans
    (elementary_successor_rank_lower (p := p) 1 W)
  rw [card_subspaces_pow_eq_card_finrank, hce 1] at hline
  rw [card_subspaces_pow_eq_card_finrank, hce 2] at hplane
  have hline' : p ^ 2 + p + 1 ≤ Nat.card {U : Submodule F V // Module.finrank F U = 1} := by
    rw [pow_one] at hline
    change (p + 1) * p + 1 ≤ Nat.card {U : Submodule F V // Module.finrank F U = 1} at hline
    have he : p ^ 2 + p + 1 = (p + 1) * p + 1 := by ring
    exact he.symm ▸ hline
  have hplane' : p ^ 2 + p + 1 ≤ Nat.card {U : Submodule F V // Module.finrank F U = 2} := by
    change 1 * p ^ 2 + (p + 1) ≤ Nat.card {U : Submodule F V // Module.finrank F U = 2} at hplane
    have he : p ^ 2 + p + 1 = 1 * p ^ 2 + (p + 1) := by ring
    exact he.symm ▸ hplane
  exact ⟨hline', hplane'⟩

/-- The projective plane counts and the zero and whole subspaces provide
a lower bound on all subspaces of a three-dimensional space. -/
theorem twice_projective_plane_add_two_le_card_submodules_finrank_three {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = 3) :
    2 * (p ^ 2 + p + 1) + 2 ≤ Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  obtain ⟨hline', hplane'⟩ := projective_plane_le_card_lines_and_planes_finrank_three hd
  have hh := Nat.add_le_add_right (Nat.add_le_add hline' hplane') 2
  exact (by omega : 2 * (p ^ 2 + p + 1) + 2 ≤ (p ^ 2 + p + 1) + (p ^ 2 + p + 1) + 2).trans
    (hh.trans (card_submodules_two_finranks_add_two_le (by decide) (by decide)
      (show 2 < Module.finrank F V by rw [hd]; decide)))

/-- Two characteristic-two moving blocks have enough coefficient
subspaces for the full weighted count. -/
theorem char_two_two_block_weight_le_card_submodules {V : Type*}
    [AddCommGroup V] [Finite V] [Module (ZMod 2) V]
    (hd : Module.finrank (ZMod 2) V = 4) :
    2 ^ 4 + 1 + (2 ^ 2 + 1) * 2 ^ 2 ≤ Nat.card (Submodule (ZMod 2) V) := by
  let F := ZMod 2
  let W := Fin 3 → F
  have hW : Module.finrank F W = 3 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hP : Module.finrank F (W × F) = Module.finrank F V := by
    rw [Module.finrank_prod, hW, Module.finrank_self, hd]
  let e : (W × F) ≃ₗ[F] V := LinearEquiv.ofFinrankEq _ _ hP
  let c : Submodule F (W × F) ≃ Submodule F V := (Submodule.orderIsoMapComap e).toEquiv
  have hce :
      Nat.card {U : Submodule F (W × F) // Module.finrank F U = 2} =
        Nat.card {U : Submodule F V // Module.finrank F U = 2} :=
    Nat.card_congr (c.subtypeEquiv (fun U => by
      change Module.finrank F U = 2 ↔ Module.finrank F (U.map e.toLinearMap) = 2
      rw [LinearEquiv.finrank_map_eq]))
  obtain ⟨h₁, h₂⟩ := projective_plane_le_card_lines_and_planes_finrank_three hW
  rw [← card_subspaces_pow_eq_card_finrank] at h₁ h₂
  have hh := (Nat.add_le_add (Nat.mul_le_mul_right (2 ^ 2) h₂) h₁).trans
    (elementary_successor_rank_lower (p := 2) 1 W)
  rw [card_subspaces_pow_eq_card_finrank, hce] at hh
  exact (Nat.add_le_add_right hh 2).trans (card_submodules_finrank_add_two_le (by decide)
    (show 2 < Module.finrank F V by rw [hd]; decide))

/-- Small exact moving dimensions also fit the elementary model in
characteristic two, and in characteristic three at dimension three. -/
theorem coprime_prime_power_total_comparison_of_small_exact_degree {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = orderOf (p : ZMod q))
    (hsmall : (p = 2 ∧ orderOf (p : ZMod q) = 2) ∨ (p ≤ 3 ∧ orderOf (p : ZMod q) = 3)) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let m := orderOf (p : ZMod q)
  have hm : 0 < m := by
    rcases hsmall with ⟨_, h⟩ | ⟨_, h⟩ <;> change m = _ at h <;> omega
  have hc' : p ^ m + 1 ≤ Nat.card (Submodule (ZMod p) (Fin m → ZMod p)) := by
    rcases hsmall with ⟨hp, hm'⟩ | ⟨hp, hm'⟩
    · change m = 2 at hm'
      have h := prime_add_three_le_card_submodules_finrank_two (V := Fin m → ZMod p)
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hm'])
      exact (by rw [hp, hm']; decide : p ^ m + 1 ≤ p + 3).trans h
    · change m = 3 at hm'
      have h := twice_projective_plane_add_two_le_card_submodules_finrank_three (V := Fin m → ZMod p)
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hm'])
      have h₂ : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hh : p ^ m + 1 ≤ 2 * (p ^ 2 + p + 1) + 2 := by
        have hps : p = 2 ∨ p = 3 := by omega
        rcases hps with h | h <;> rw [h, hm'] <;> decide
      exact hh.trans h
  exact coprime_prime_power_total_comparison_of_lt_two_order_of_capacity S B hi hc (by
    dsimp only at hd ⊢
    change 0 < orderOf (p : ZMod q) at hm
    omega) (Or.inl hc')

set_option maxHeartbeats 1300000 in
/-- Outside the bottom stabilizer, an exact moving dimension of at most
two leaves at most two subgroups above any fixed projection. -/
theorem split_projection_fiber_card_le_two_outside_stabilizer {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = orderOf (p : ZMod q))
    (h₂ : orderOf (p : ZMod q) ≤ 2)
    (J : Subgroup G) (hJ : ¬ J ≤ linearSubspaceStabilizer ρ L) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤ 2 := by
  classical
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let C := SplitIntervalCoordinates Y ρ L
  let f := splitIntervalCoordinates Y ρ L hL
  let S := {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J}
  let T := {z : C // z.val.1 = J}
  let g (K : S) : T := ⟨f K.val, K.property⟩
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype T := Fintype.ofFinite _
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  have hl : L ≤ M := le_invariantSpan σ L
  have hne : L ≠ M := by
    intro he
    apply hJ
    intro x hx
    have hInv (g : J) (v : V) (hv : v ∈ L) : ρ g.val v ∈ L :=
      he.symm ▸ invariantSpan_invariant σ L g v (hl hv)
    exact ⟨hInv ⟨x, hx⟩, hInv ⟨x⁻¹, J.inv_mem hx⟩⟩
  have hdim : Module.finrank F (V ⧸ M) < orderOf (p : ZMod q) := by
    have hm := M.finrank_quotient_add_finrank
    have hh := L.finrank_quotient_add_finrank
    have hm' := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl hne)
    dsimp [F] at hm hh hm' ⊢
    omega
  have hτ : τ = 1 := pgroup_linear_action_eq_one_of_small_degree (hG.to_subgroup J) hc
    (prime_not_dvd_pow_sub_one_of_lt_order hdim) τ
  have hm (z : T) : Nat.card {K // g K = z} = 1 := by
    let e : {K // g K = z} ≃ {K // f K = z.val} :=
      { toFun := fun K => ⟨K.val.val, congrArg Subtype.val K.property⟩
        invFun := fun K => ⟨⟨K.val, by
          exact (congrArg (fun z : C => z.val.1) K.property).trans z.property⟩,
          Subtype.ext K.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_splitIntervalCoordinates_fiber Y ρ L hL z.val
      (relIndex_cast_ne_zero_of_coprime_prime_power Y hi hc _ z.val.property.1)]
    apply splitCoordinateMultiplicity_eq_one_of_quotient_action_eq_one
    let σ' := ρ.comp z.val.val.1.subtype
    let M' := invariantSpan σ' L
    let hD (x : z.val.val.1) := z.val.property.2.2 x.val x.property
    have hMD := invariantSpan_le σ' z.val.property.2.1 hD
    have ht : quotientModuleAction σ' M' (invariantSpan_invariant σ' L) = 1 := by
      change saturatedProjectionAction ρ L z.val.val.1 = 1
      rw [z.property]
      exact hτ
    exact (quotient_action_eq_one_iff_sub_mem σ' z.val.val.2 hD).mpr
      (fun x v => hMD ((quotient_action_eq_one_iff_sub_mem σ' M' _).mp ht x v))
  let j (z : T) := z.val.val.2.map M.mkQ
  have hMZ (z : T) : M ≤ z.val.val.2 := by
    apply invariantSpan_le σ z.val.property.2.1
    intro x
    exact z.val.property.2.2 x.val (Eq.mp (congrArg (fun U : Subgroup G => x.val ∈ U) z.property.symm) x.property)
  have hj : Function.Injective j := by
    intro x y he
    have hh := congrArg (fun D : Submodule F (V ⧸ M) => D.comap M.mkQ) he
    change (x.val.val.2.map M.mkQ).comap M.mkQ = (y.val.val.2.map M.mkQ).comap M.mkQ at hh
    rw [Submodule.comap_map_eq, Submodule.comap_map_eq, Submodule.ker_mkQ,
      sup_eq_left.mpr (hMZ x), sup_eq_left.mpr (hMZ y)] at hh
    exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm) hh))
  have hd' : Module.finrank F (V ⧸ M) ≤ 1 := by
    change Module.finrank (ZMod p) (V ⧸ M) < _ at hdim
    dsimp [F] at ⊢
    omega
  change Nat.card S ≤ 2
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
  simp only [hm, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Nat.cast_id]
  exact ((Nat.card_eq_fintype_card (α := T)).symm.trans_le
    (Nat.card_le_card_of_injective j hj)).trans (card_submodule_le_two_of_finrank_le_one hd')

open Classical in
set_option maxHeartbeats 1300000 in
/-- At the first active dimension, an inactive projection contributes
at most all coefficient subspaces, and an active projection contributes
at most the field power plus one. -/
theorem split_projection_fiber_card_le_at_first_active_dimension {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = orderOf (p : ZMod q))
    (J : Subgroup G) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      (if saturatedProjectionAction ρ L J = 1 then Nat.card (Submodule (ZMod p) (V ⧸ L))
        else p ^ orderOf (p : ZMod q) + 1) := by
  classical
  let F := ZMod p
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Fintype T := Fintype.ofFinite _
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
  by_cases hJ : saturatedProjectionAction ρ L J = 1
  · rw [if_pos hJ]
    exact split_inactive_projection_coordinate_sum_le Y ρ L J hJ
  · rw [if_neg hJ]
    let t (z : T) : Bool := decide (z.val.val.2 = L)
    have ht : Function.Injective t := by
      intro x y he
      have hx := kernel_intersection_eq_bottom_or_top_at_exact_degree hG hc Y ρ L hd x.val
        (x.property.symm ▸ hJ)
      have hy := kernel_intersection_eq_bottom_or_top_at_exact_degree hG hc Y ρ L hd y.val
        (y.property.symm ▸ hJ)
      have ht' : x.val.val.2 = L ↔ y.val.val.2 = L := by
        change decide (x.val.val.2 = L) = decide (y.val.val.2 = L) at he
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq] at he
        exact he
      have hh : x.val.val.2 = y.val.val.2 := by
        rcases hx with hx | hx
        · exact hx.trans (ht'.mp hx).symm
        · rcases hy with hy | hy
          · exact (ht'.mpr hy).trans hy.symm
          · exact hx.trans hy.symm
      exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm) hh))
    let w (b : Bool) : ℕ := if b then p ^ orderOf (p : ZMod q) else 1
    have hb (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ w (t z) := by
      by_cases h : z.val.val.2 = L
      · have ht' : t z = true := (Bool.decide_iff _).mpr h
        rw [ht']
        change splitCoordinateMultiplicity Y ρ L z.val ≤ p ^ orderOf (p : ZMod q)
        rw [← hd]
        exact splitCoordinateMultiplicity_le_prime_pow_relative_dimension Y ρ L z.val
      · have ht' : t z = false := (Bool.decide_false_iff _).mpr h
        rw [ht', show w false = 1 from rfl]
        exact (splitCoordinateMultiplicity_eq_one_of_lt_intersection_at_exact_degree hG hc Y ρ L hd _
          (lt_of_le_of_ne z.val.property.2.1 (Ne.symm h))).le
    calc
      _ ≤ ∑ z : T, w (t z) := Finset.sum_le_sum (fun z _ => hb z)
      _ = ∑ b ∈ Finset.univ.image t, w b := (Finset.sum_image ht.injOn).symm
      _ ≤ ∑ b : Bool, w b := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := by rw [Fintype.sum_bool]; rfl

/-- Restricting the projection interval to a subgroup with relative
index at most a given prime power bounds its count by that rank. -/
theorem card_projection_interval_inside_le_elementary {G : Type*} [Group G] [Finite G]
    {q b c : ℕ} [Fact q.Prime] (Y S : Subgroup G)
    (hi : Y.relIndex S = q ^ c) (hcb : c ≤ b) :
    Nat.card {J : {J : Subgroup G // Y ≤ J} // J.val ≤ S} ≤
      Nat.card (Subgroup (Multiplicative (Fin b → ZMod q))) := by
  let I := {J : {J : Subgroup G // Y ≤ J} // J.val ≤ S}
  let Y' := Y.subgroupOf S
  obtain ⟨e, _⟩ := prime_power_interval_rank_embedding Y' hi
  let k (J : I) : {K : Subgroup S // Y' ≤ K} :=
    ⟨J.val.val.subgroupOf S, fun _ hx => J.val.property hx⟩
  have hk : Function.Injective k := by
    intro K K' he
    have hh := congrArg Subtype.val he
    apply Subtype.ext
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have hy : (⟨x, K.property hx⟩ : S) ∈ (k K).val := hx
      rw [hh] at hy
      exact hy
    · intro hx
      have hy : (⟨x, K'.property hx⟩ : S) ∈ (k K').val := hx
      rw [← hh] at hy
      exact hy
  let j := elementary_initial_coordinates (p := q) hcb
  exact Nat.card_le_card_of_injective (fun J => (e (k J)).map j)
    ((Subgroup.map_injective (elementary_initial_coordinates_injective hcb)).comp (e.injective.comp hk))


open Classical in
set_option maxHeartbeats 1300000 in
/-- Aggregate projection bounds when only projections inside a given proper
subgroup can contribute beyond the coefficient subspace count. -/
theorem split_interval_card_le_of_proper_subgroup_projection_bounds {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q b : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ (b + 1))
    {n₀ : ℕ} (hsize : Nat.card (Submodule (ZMod p) (V ⧸ L)) ≤ n₀)
    (S : Subgroup G) (hYS : Y ≤ S) (hst : S ≠ ⊤)
    (hbound : ∀ J : Subgroup G, let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        (if J ≤ S then n₀ else Nat.card (Submodule (ZMod p) (V ⧸ L)))) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let T := Multiplicative (Fin (b + 1) → ZMod q)
    let T₀ := Multiplicative (Fin b → ZMod q)
    let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
    Nat.card {K : Subgroup E // B ≤ K} ≤
      C * Nat.card (Subgroup T) + (n₀ - C) * Nat.card (Subgroup T₀) := by
  classical
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let I := {J : Subgroup G // Y ≤ J}
  let I₀ := {J : I // J.val ≤ S}
  let T := Multiplicative (Fin (b + 1) → ZMod q)
  let T₀ := Multiplicative (Fin b → ZMod q)
  let Z := {K : Subgroup E // B ≤ K}
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype I := Fintype.ofFinite _
  let : Fintype I₀ := Fintype.ofFinite _
  let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
  let n := n₀ - C
  have hn : C + n = n₀ := by dsimp [n]; omega
  let f (K : Z) : I := ⟨K.val.map SemidirectProduct.rightHom, (splitIntervalCoordinates Y ρ L hL K).property.1⟩
  have hb (J : I) : Nat.card {K // f K = J} ≤ C + (if J.val ≤ S then n else 0) := by
    let e : {K // f K = J} ≃ {K : Z // K.val.map SemidirectProduct.rightHom = J.val} :=
      Equiv.subtypeEquivRight (fun K => ⟨fun h => congrArg Subtype.val h,
        fun h => Subtype.ext (show (f K).val = J.val from h)⟩)
    rw [Nat.card_congr e]
    have hh := hbound J.val
    by_cases h : J.val ≤ S
    · rw [if_pos h, hn]
      exact hh.trans_eq (if_pos h)
    · rw [if_neg h, add_zero]
      exact hh.trans_eq (if_neg h)
  have hcount : Nat.card Z ≤ C * Nat.card I + n * Nat.card I₀ := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
    calc
      _ ≤ ∑ J : I, (C + if J.val ≤ S then n else 0) := Finset.sum_le_sum (fun j _ => hb j)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hI₀ : Fintype.card I₀ = (Finset.univ.filter (fun j : I => j.val ≤ S)).card :=
          Fintype.card_subtype _
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hI₀, Nat.card_eq_fintype_card, Nat.cast_id]
        simp only [Nat.mul_comm]
  obtain ⟨e, _⟩ := prime_power_interval_rank_embedding Y hi
  have hI : Nat.card I ≤ Nat.card (Subgroup T) := Finite.card_le_of_embedding e
  have hq : q.Prime := Fact.out
  obtain ⟨c, hc', hec⟩ := (Nat.dvd_prime_pow hq).mp (hi ▸ Subgroup.relIndex_dvd_index_of_le hYS)
  have hcb : c ≤ b := by
    by_contra! h
    have he : c = b + 1 := by omega
    subst c
    have hh := Subgroup.relIndex_mul_index hYS
    rw [hec, hi] at hh
    have hOne : S.index = 1 := by
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _) (hh.trans (mul_one _).symm)
    exact hst (Subgroup.index_eq_one.mp hOne)
  have hI₀ : Nat.card I₀ ≤ Nat.card (Subgroup T₀) :=
    card_projection_interval_inside_le_elementary Y S hec hcb
  exact hcount.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hI) (Nat.mul_le_mul_left _ hI₀))

open Classical in
theorem split_interval_card_le_of_proper_stabilizer_projection_bounds {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q b : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ (b + 1))
    {n₀ : ℕ} (hsize : Nat.card (Submodule (ZMod p) (V ⧸ L)) ≤ n₀)
    (hst : linearSubspaceStabilizer ρ L ≠ ⊤)
    (hbound : ∀ J : Subgroup G, let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        (if J ≤ linearSubspaceStabilizer ρ L then n₀ else Nat.card (Submodule (ZMod p) (V ⧸ L)))) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let T := Multiplicative (Fin (b + 1) → ZMod q)
    let T₀ := Multiplicative (Fin b → ZMod q)
    let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
    Nat.card {K : Subgroup E // B ≤ K} ≤
      C * Nat.card (Subgroup T) + (n₀ - C) * Nat.card (Subgroup T₀) :=
  split_interval_card_le_of_proper_subgroup_projection_bounds Y ρ L hL hi hsize
    (linearSubspaceStabilizer ρ L) (fun y hy => ⟨hL y hy, hL y⁻¹ (Y.inv_mem hy)⟩) hst hbound

theorem split_interval_card_le_first_active_dimension_proper_stabilizer {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q b : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ (b + 1))
    (hd : Module.finrank (ZMod p) (V ⧸ L) = orderOf (p : ZMod q))
    (hsize : Nat.card (Submodule (ZMod p) (V ⧸ L)) ≤ p ^ orderOf (p : ZMod q) + 1)
    (hst : linearSubspaceStabilizer ρ L ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let T := Multiplicative (Fin (b + 1) → ZMod q)
    let T₀ := Multiplicative (Fin b → ZMod q)
    let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
    Nat.card {K : Subgroup E // B ≤ K} ≤
      C * Nat.card (Subgroup T) + (p ^ orderOf (p : ZMod q) + 1 - C) * Nat.card (Subgroup T₀) := by
  classical
  refine split_interval_card_le_of_proper_stabilizer_projection_bounds Y ρ L hL hi hsize hst ?_
  intro J
  have hf := split_projection_fiber_card_le_at_first_active_dimension hG hc Y ρ L hL hi hd J
  by_cases h : saturatedProjectionAction ρ L J = 1
  · rw [if_pos h] at hf
    exact hf.trans (by split <;> first | exact hsize | rfl)
  · rw [if_neg h] at hf
    have hJS := (greatest_active_projection_at_exact_degree hG hc ρ L hd ⟨J, h⟩).2 J h
    exact hf.trans_eq (if_pos hJS).symm

set_option maxHeartbeats 1300000 in
/-- Aggregate a model's active projection bounds with all coefficient
subspaces over inactive projections. -/
theorem split_model_card_ge_of_marked_projection_bounds {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (hi : Nat.card G = q ^ a)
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
  have hidx : (⊥ : Subgroup G).index = q ^ a := Subgroup.index_bot.trans hi
  have hn : C₀ + n = n₀ := by
    change C₀ ≤ _ at hsize
    dsimp [n]
    omega
  have hbound (J : Subgroup G) :
      C₀ + (if P J then n else 0) ≤ Nat.card {K // f K = J} := by
    let T := {z : C // z.val.1 = J}
    let : Fintype T := Fintype.ofFinite _
    change _ ≤ Nat.card {K : Z // K.val.map SemidirectProduct.rightHom = J}
    rw [split_projection_fiber_card_eq_coordinate_sum hc ⊥ ρ ⊥ h0 hidx J]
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

theorem split_model_card_ge_of_active_projection_count {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (hi : Nat.card G = q ^ a)
    (ρ : G →* V ≃ₗ[ZMod p] V) (hd : Module.finrank (ZMod p) V = orderOf (p : ZMod q))
    (hm : 0 < orderOf (p : ZMod q))
    (hsize : Nat.card (Submodule (ZMod p) V) ≤ p ^ orderOf (p : ZMod q) + 1) :
    let C₀ := Nat.card (Submodule (ZMod p) V)
    C₀ * Nat.card (Subgroup G) + (p ^ orderOf (p : ZMod q) + 1 - C₀) *
      Nat.card {J : Subgroup G // ρ.comp J.subtype ≠ 1} ≤
        Nat.card (Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) := by
  classical
  refine split_model_card_ge_of_marked_projection_bounds hc hi ρ
    (fun J => ρ.comp J.subtype ≠ 1) hsize (fun _ h => not_not.mp h) ?_
  intro J h _
  let F := ZMod p
  let T := {z : SplitIntervalCoordinates ⊥ ρ ⊥ // z.val.1 = J}
  have hd' : Module.finrank F (V ⧸ (⊥ : Submodule F V)) = orderOf (p : ZMod q) :=
    ((⊥ : Submodule F V).quotEquivOfEqBot rfl).finrank_eq.trans hd
  have hbot : (⊥ : Submodule F V) ≠ ⊤ := by
    intro he
    have hh := congrArg (fun U : Submodule F V => Module.finrank F U) he
    rw [finrank_bot, finrank_top, hd] at hh
    exact hm.ne hh
  let z₀ : T := ⟨⟨(J, ⊥), bot_le, bot_le, by
    intro g _ v hv
    rw [show v = 0 by simpa only [Submodule.mem_bot] using hv, map_zero]
    exact Submodule.zero_mem _⟩, rfl⟩
  let z₁ : T := ⟨⟨(J, ⊤), bot_le, bot_le, fun _ _ _ _ => Submodule.mem_top⟩, rfl⟩
  let g (b : Bool) := if b then z₀ else z₁
  have hd₂ : Module.finrank F (V ⧸ (⊥ : Submodule F V)) < 2 * orderOf (p : ZMod q) := by
    rw [hd']; omega
  have hsum₀ : splitCoordinateMultiplicity ⊥ ρ ⊥ z₀.val = p ^ orderOf (p : ZMod q) := by
    rw [splitCoordinateMultiplicity_eq_if_of_lt_two_order hG hc ⊥ ρ ⊥ hd₂ (Or.inl hd'.le) z₀.val]
    refine if_pos ⟨by rw [Subgroup.bot_subgroupOf, Subgroup.map_bot], ?_⟩
    intro ht
    apply h
    have hh := (quotient_action_eq_one_iff_sub_mem (ρ.comp J.subtype) ⊥ _).mp ht
    ext u v
    change (ρ.comp J.subtype) u v = v
    exact sub_eq_zero.mp (by simpa only [Submodule.mem_bot] using hh u v)
  have hsum₁ : splitCoordinateMultiplicity ⊥ ρ ⊥ z₁.val = 1 := by
    apply splitCoordinateMultiplicity_eq_one_of_quotient_action_eq_one
    exact (quotient_action_eq_one_iff_sub_mem _ _ _).mpr (fun _ _ => Submodule.mem_top)
  have hg : Function.Injective g := by
    intro x y he
    cases x <;> cases y
    · rfl
    · exact (hbot (congrArg (fun z : T => z.val.val.2) he).symm).elim
    · exact (hbot (congrArg (fun z : T => z.val.val.2) he)).elim
    · rfl
  calc
    _ = ∑ b : Bool, splitCoordinateMultiplicity ⊥ ρ ⊥ (g b).val := by
      rw [Fintype.sum_bool]
      change _ = splitCoordinateMultiplicity ⊥ ρ ⊥ z₀.val +
        splitCoordinateMultiplicity ⊥ ρ ⊥ z₁.val
      rw [hsum₀, hsum₁]
    _ = ∑ z ∈ Finset.univ.image g, splitCoordinateMultiplicity ⊥ ρ ⊥ z.val := by
      rw [Finset.sum_image hg.injOn]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- A prime dividing the order of the nonzero field elements gives a
faithful action of the cyclic prime group by field scalars. -/
theorem exists_injective_prime_character_into_field_units {K : Type*}
    [Field K] [Finite K] {q : ℕ} [Fact q.Prime] (hq : q ∣ Nat.card K - 1) :
    ∃ ψ : Multiplicative (ZMod q) →* Kˣ, Function.Injective ψ := by
  rw [← Nat.card_units] at hq
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q hq
  have hx' : Nat.card (Subgroup.zpowers x) = q := by rw [Nat.card_zpowers, hx]
  have hq' : Nat.card (Multiplicative (ZMod q)) = q := by
    change Nat.card (ZMod q) = q
    simp [Nat.card_eq_fintype_card, ZMod.card]
  let e : Multiplicative (ZMod q) ≃* Subgroup.zpowers x := mulEquivOfPrimeCardEq hq' hx'
  exact ⟨(Subgroup.zpowers x).subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective⟩

/-- A subspace over the extension field supplies a coordinate of the
model over the coefficient field. -/
noncomputable def scalarModelCoordinate {G K V : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] [Field K] [Algebra (ZMod p) K]
    [AddCommGroup V] [Module (ZMod p) V] [Module K V] [IsScalarTower (ZMod p) K V]
    (χ : G →* Kˣ) (J : Subgroup G) (D : Submodule K V) :
    SplitIntervalCoordinates ⊥ ((extensionFieldUnitAction (ZMod p) K V).comp χ) ⊥ :=
  ⟨(J, D.restrictScalars (ZMod p)), bot_le, bot_le, fun g _ v hv => by
    change ((χ g : Kˣ) : K) • v ∈ D
    exact D.smul_mem _ hv⟩

/-- Over a projection with nontrivial scalar action, each extension-field
subspace has one section for every element of its quotient. -/
theorem scalarModelCoordinate_multiplicity_of_active {G K V : Type*} [Group G]
    {p : ℕ} [Fact p.Prime] [Field K] [Algebra (ZMod p) K]
    [AddCommGroup V] [Module (ZMod p) V] [Module K V] [IsScalarTower (ZMod p) K V]
    (χ : G →* Kˣ) (J : Subgroup G) (D : Submodule K V)
    (hJ : χ.comp J.subtype ≠ 1) :
    splitCoordinateMultiplicity ⊥ ((extensionFieldUnitAction (ZMod p) K V).comp χ) ⊥
      (scalarModelCoordinate (p := p) χ J D) = Nat.card (V ⧸ D.restrictScalars (ZMod p)) := by
  let F := ZMod p
  let ρ := (extensionFieldUnitAction F K V).comp χ
  let C := D.restrictScalars F
  let z := scalarModelCoordinate (p := p) χ J D
  let τ := quotientModuleAction (ρ.comp J.subtype) C (fun g => z.property.2.2 g.val g.property)
  let A := linear_fixed_submodule ((⊥ : Subgroup G).subgroupOf J) τ
  let B := linear_fixed_submodule ⊤ τ
  have hA : A = ⊤ := by
    apply top_unique
    intro v _ g hg
    have hg' : g = 1 := Subtype.ext (Subgroup.mem_bot.mp hg)
    rw [hg', map_one]
    rfl
  have hg : ∃ g : J, χ g.val ≠ 1 := by
    by_contra! h
    apply hJ
    exact MonoidHom.ext h
  obtain ⟨g, hg⟩ := hg
  have hu : (χ g.val : K) - 1 ≠ 0 := by
    intro hz
    exact hg (Units.ext (sub_eq_zero.mp hz))
  have hB : B = ⊥ := by
    apply bot_unique
    intro x hx
    obtain ⟨v, rfl⟩ := C.mkQ_surjective x
    have h := hx g (Subgroup.mem_top g)
    change C.mkQ ((χ g.val : K) • v) = C.mkQ v at h
    have hv : ((χ g.val : K) - 1) • v ∈ D := by
      change ((χ g.val : K) - 1) • v ∈ C
      rw [← Submodule.ker_mkQ C, LinearMap.mem_ker, sub_smul, one_smul, map_sub, h, sub_self]
    have hv' := D.smul_mem ((χ g.val : K) - 1)⁻¹ hv
    rw [smul_smul, inv_mul_cancel₀ hu, one_smul] at hv'
    change v ∈ C at hv'
    rw [← Submodule.ker_mkQ C] at hv'
    simpa only [Submodule.mem_bot] using LinearMap.mem_ker.mp hv'
  change Nat.card (A ⧸ B.comap A.subtype) = _
  rw [hB, Submodule.comap_bot, Submodule.ker_subtype, Nat.card_congr (Submodule.quotEquivOfEqBot _ rfl).toEquiv]
  exact hA ▸ Nat.card_congr Submodule.topEquiv.toEquiv

/-- Graphs of scalar maps and the vertical line give distinct lines
of a plane over the extension field. -/
theorem exists_field_plane_line_embedding (K : Type*) [Field K] :
    ∃ e : Option K ↪ Submodule K (K × K), ∀ x, Module.finrank K (e x) = 1 := by
  let f (u : K) : K →ₗ[K] K × K := LinearMap.id.prod (u • LinearMap.id)
  let D : Submodule K (K × K) := (⊥ : Submodule K K).prod ⊤
  let e (x : Option K) := x.elim D (fun u => (f u).range)
  have he : Function.Injective e := by
    intro x y heq
    have hmem (u : K) : (1, u) ∈ (f u).range := by
      exact ⟨1, by change (1, u * 1) = (1, u); rw [mul_one]⟩
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some v =>
        have hh : (1, v) ∈ D := (show D = (f v).range from heq).symm ▸ hmem v
        exact (one_ne_zero (show (1 : K) = 0 from hh.1)).elim
    | some u =>
      cases y with
      | none =>
        have hh : (1, u) ∈ D := (show (f u).range = D from heq) ▸ hmem u
        exact (one_ne_zero (show (1 : K) = 0 from hh.1)).elim
      | some v =>
        have hh : (1, u) ∈ (f v).range := (show (f u).range = (f v).range from heq) ▸ hmem u
        obtain ⟨t, ht⟩ := hh
        change (t, v * t) = (1, u) at ht
        have h₁ := congrArg Prod.fst ht
        have h₂ := congrArg Prod.snd ht
        change t = 1 at h₁
        change v * t = u at h₂
        rw [h₁, mul_one] at h₂
        exact congrArg some h₂.symm
  refine ⟨⟨e, he⟩, ?_⟩
  intro x
  cases x with
  | none =>
    change Module.finrank K D = 1
    have hf' : Function.Injective ((LinearMap.snd K K K).comp D.subtype) := by
      intro x y hh
      have hx : x.val.1 = 0 := by simpa only [Submodule.mem_bot] using (show x.val.1 ∈ (⊥ : Submodule K K) from x.property.1)
      have hy : y.val.1 = 0 := by simpa only [Submodule.mem_bot] using (show y.val.1 ∈ (⊥ : Submodule K K) from y.property.1)
      exact Subtype.ext (Prod.ext (hx.trans hy.symm) hh)
    have hs : Function.Surjective ((LinearMap.snd K K K).comp D.subtype) := fun y =>
      ⟨⟨(0, y), Submodule.zero_mem _, Submodule.mem_top⟩, rfl⟩
    exact (LinearEquiv.ofBijective _ ⟨hf', hs⟩).finrank_eq.trans (Module.finrank_self K)
  | some u =>
    change Module.finrank K (f u).range = 1
    have hf' : Function.Injective (f u) := fun _ _ h => congrArg Prod.fst h
    exact (LinearEquiv.ofInjective _ hf').finrank_eq.symm.trans (Module.finrank_self K)

set_option maxHeartbeats 1300000 in
/-- Over an active projection, the scalar model realizes both extremes
and one family of sections over every extension-field line. -/
theorem scalar_plane_active_projection_coordinate_sum_ge {G K : Type*}
    [Group G] [Finite G] [Field K] [Finite K]
    {p d : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hK : Module.finrank (ZMod p) K = d)
    (χ : G →* Kˣ) (J : Subgroup G) (hJ : χ.comp J.subtype ≠ 1)
    [Fintype {z : SplitIntervalCoordinates ⊥ ((extensionFieldUnitAction (ZMod p) K (K × K)).comp χ) ⊥ //
      z.val.1 = J}] :
    p ^ (2 * d) + 1 + (p ^ d + 1) * p ^ d ≤
      ∑ z : {z : SplitIntervalCoordinates ⊥ ((extensionFieldUnitAction (ZMod p) K (K × K)).comp χ) ⊥ //
        z.val.1 = J},
        splitCoordinateMultiplicity ⊥ ((extensionFieldUnitAction (ZMod p) K (K × K)).comp χ) ⊥ z.val := by
  classical
  let F := ZMod p
  let V := K × K
  let ρ := (extensionFieldUnitAction F K V).comp χ
  let T := {z : SplitIntervalCoordinates ⊥ ρ ⊥ // z.val.1 = J}
  obtain ⟨e, he⟩ := exists_field_plane_line_embedding K
  let D : Bool ⊕ Option K → Submodule K V :=
    Sum.elim (fun b => if b then ⊥ else ⊤) e
  have hf (x : Bool ⊕ Option K) :
      Module.finrank K (D x) = Sum.elim (fun b => if b then 0 else 2) (fun _ => 1) x := by
    rcases x with b | x
    · cases b
      · change Module.finrank K (⊤ : Submodule K (K × K)) = 2
        rw [finrank_top, Module.finrank_prod, Module.finrank_self]
      · change Module.finrank K (⊥ : Submodule K (K × K)) = 0
        exact finrank_bot K _
    · exact he x
  have hD : Function.Injective D := by
    intro x y heq
    have hh := congrArg (fun U : Submodule K V => Module.finrank K U) heq
    rw [hf, hf] at hh
    rcases x with b | x <;> rcases y with b' | y
    · cases b <;> cases b' <;> simp_all
    · cases b <;> simp at hh
    · cases b' <;> simp at hh
    · exact congrArg Sum.inr (e.injective heq)
  let f (x : Bool ⊕ Option K) : T := ⟨scalarModelCoordinate (p := p) χ J (D x), rfl⟩
  have hfi : Function.Injective f := by
    intro x y hh
    apply hD
    exact Submodule.restrictScalars_injective F K V (congrArg (fun z : T => z.val.val.2) hh)
  have hcard (U : Submodule K V) :
      Nat.card (V ⧸ U.restrictScalars F) = p ^ (2 * d - d * Module.finrank K U) := by
    let D' := U.restrictScalars F
    let : Finite (V ⧸ D') := Finite.of_surjective D'.mkQ D'.mkQ_surjective
    let : Fintype (V ⧸ D') := Fintype.ofFinite _
    have hdV : Module.finrank K V = 2 := by
      change Module.finrank K (K × K) = 2
      rw [Module.finrank_prod, Module.finrank_self]
    have hV := (Module.finrank_mul_finrank F K V).symm
    rw [hK, hdV] at hV
    have hU := (Module.finrank_mul_finrank F K U).symm
    rw [hK] at hU
    have hq := D'.finrank_quotient_add_finrank
    change Module.finrank F (V ⧸ D') + Module.finrank F U = Module.finrank F V at hq
    have heq : Module.finrank F (V ⧸ D') = 2 * d - d * Module.finrank K U := by omega
    change Nat.card (V ⧸ D') = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card, heq]
  let w : Bool ⊕ Option K → ℕ := Sum.elim (fun b => if b then p ^ (2 * d) else 1) (fun _ => p ^ d)
  have hw (x : Bool ⊕ Option K) : splitCoordinateMultiplicity ⊥ ρ ⊥ (f x).val = w x := by
    change splitCoordinateMultiplicity ⊥ ρ ⊥ (scalarModelCoordinate (p := p) χ J (D x)) = _
    rw [scalarModelCoordinate_multiplicity_of_active χ J (D x) hJ, hcard, hf]
    rcases x with b | x
    · cases b
      · change p ^ (2 * d - d * 2) = 1
        rw [Nat.mul_comm d 2, Nat.sub_self, pow_zero]
      · change p ^ (2 * d - d * 0) = p ^ (2 * d)
        rw [Nat.mul_zero, Nat.sub_zero]
    · change p ^ (2 * d - d * 1) = p ^ d
      rw [mul_one, two_mul, Nat.add_sub_cancel]
  let : Fintype K := Fintype.ofFinite _
  have hK' : Nat.card K = p ^ d := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card, hK]
  calc
    _ = ∑ x, w x := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [w, Sum.elim_inl, if_true, Bool.false_eq_true, if_false, Sum.elim_inr,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_option,
        ← Nat.card_eq_fintype_card (α := K), hK', Nat.cast_id]
    _ = ∑ x, splitCoordinateMultiplicity ⊥ ρ ⊥ (f x).val :=
      Finset.sum_congr rfl fun x _ => (hw x).symm
    _ = ∑ z ∈ Finset.univ.image f, splitCoordinateMultiplicity ⊥ ρ ⊥ z.val := by
      rw [Finset.sum_image hfi.injOn]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- If the multiplicative order is two, the degree-two finite field
supplies the prime character for the two-block scalar model. -/
theorem exists_degree_two_scalar_model_character {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hm : orderOf (p : ZMod q) = 2) :
    ∃ ψ : Multiplicative (ZMod q) →* (GaloisField p 2)ˣ, Function.Injective ψ := by
  apply exists_injective_prime_character_into_field_units
  rw [GaloisField.card p 2 (by decide)]
  exact prime_dvd_pow_sub_one_iff_order_dvd.mpr (hm ▸ dvd_rfl)

/-- For the scalar two-block model, an inactive projection realizes every
coefficient subspace and an active one realizes the weighted two-block count. -/
theorem scalar_plane_model_card_ge_of_active_projection_count {G K : Type*}
    [Group G] [Finite G] [Field K] [Finite K]
    {p q a d : ℕ} [Fact p.Prime] [Fact q.Prime] [Algebra (ZMod p) K]
    (hc : p.Coprime q) (hi : Nat.card G = q ^ a)
    (hK : Module.finrank (ZMod p) K = d) (χ : G →* Kˣ)
    (hsize : Nat.card (Submodule (ZMod p) (K × K)) ≤ p ^ (2 * d) + 1 + (p ^ d + 1) * p ^ d) :
    let V := K × K
    let C₀ := Nat.card (Submodule (ZMod p) V)
    let ρ := (extensionFieldUnitAction (ZMod p) K V).comp χ
    C₀ * Nat.card (Subgroup G) + (p ^ (2 * d) + 1 + (p ^ d + 1) * p ^ d - C₀) *
      Nat.card {J : Subgroup G // χ.comp J.subtype ≠ 1} ≤
        Nat.card (Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) := by
  refine split_model_card_ge_of_marked_projection_bounds hc hi _ (fun J => χ.comp J.subtype ≠ 1)
    hsize ?_ (fun J h _ => scalar_plane_active_projection_coordinate_sum_ge hK χ J h)
  intro J h
  have he := not_not.mp h
  apply MonoidHom.ext
  intro g
  change extensionFieldUnitAction (ZMod p) K (K × K) (χ g.val) = 1
  have hg : χ g.val = 1 := DFunLike.congr_fun he g
  rw [hg, map_one]

/-- Every subgroup of the unmarked coordinates gives an active projection
by adjoining the whole marked line. -/
theorem card_unmarked_subgroups_le_card_active_projections {H : Type*}
    [Group H] {q b : ℕ} [Fact q.Prime]
    (ψ : Multiplicative (ZMod q) →* H) (hψ : Function.Injective ψ) :
    let T₀ := Multiplicative (Fin b → ZMod q)
    let T := Multiplicative ((Fin b → ZMod q) × ZMod q)
    let pr : T →* Multiplicative (ZMod q) :=
      { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
        map_one' := rfl, map_mul' := fun _ _ => rfl }
    Nat.card (Subgroup T₀) ≤ Nat.card {J : Subgroup T // (ψ.comp pr).comp J.subtype ≠ 1} := by
  let T₀ := Multiplicative (Fin b → ZMod q)
  let T := Multiplicative ((Fin b → ZMod q) × ZMod q)
  let pr : T →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
        map_one' := rfl, map_mul' := fun _ _ => rfl }
  let π : T →* T₀ :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).1,
        map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hπ : Function.Surjective π := fun x => ⟨Multiplicative.ofAdd (Multiplicative.toAdd x, 0), rfl⟩
  let f (J : Subgroup T₀) : {K : Subgroup T // (ψ.comp pr).comp K.subtype ≠ 1} :=
    ⟨J.comap π, by
      intro h
      let g : J.comap π := ⟨Multiplicative.ofAdd (0, 1), J.one_mem⟩
      have hh := DFunLike.congr_fun h g
      have hg : ψ (Multiplicative.ofAdd (1 : ZMod q)) = ψ 1 := hh.trans (map_one ψ).symm
      exact one_ne_zero (show (1 : ZMod q) = 0 from hψ hg)⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h => Subgroup.comap_injective hπ (congrArg Subtype.val h))

set_option maxHeartbeats 1800000 in
/-- A bottom action surviving global saturation in at most one moving-block
dimension forces unit multiplicity, even if the image has higher prime-power order. -/
theorem split_prime_power_comparison_of_exact_degree_active_bottom {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p q a : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V)
    (L : Submodule (ZMod p) V) (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (hG : IsPGroup q G) (hi : Y.index = q ^ a) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) (V ⧸ L) ≤ orderOf (p : ZMod q))
    (hY : (quotientModuleAction ρ (invariantSpan ρ L) (invariantSpan_invariant ρ L)).comp
      Y.subtype ≠ 1) :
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
  let Y' := Y.subgroupOf J
  let τ := quotientModuleAction (ρ.comp J.subtype) D (fun g => z.property.2.2 g.val g.property)
  let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
  by_cases he : D = L
  · have hact : τ.comp Y'.subtype ≠ 1 := by
      intro ht
      apply hY
      let N := invariantSpan ρ L
      have hh := (quotient_action_eq_one_iff_sub_mem ((ρ.comp J.subtype).comp Y'.subtype)
        D (fun g => z.property.2.2 g.val.val g.val.property)).mp ht
      apply (quotient_action_eq_one_iff_sub_mem
        (ρ.comp Y.subtype) N _).mpr
      intro g v
      refine le_invariantSpan _ L ?_
      rw [← he]
      exact hh ⟨⟨g.val, z.property.1 g.property⟩, g.property⟩ v
    have hf := linear_fixed_submodule_top_eq_bot_at_exact_degree
      ((hG.to_subgroup J).to_subgroup Y') hc (τ.comp Y'.subtype)
      ((finrank_quotient_le_of_le z.property.2.1).trans hd) hact
    have hA : linear_fixed_submodule Y' τ = ⊥ := by
      ext v
      rw [← hf]
      exact ⟨fun hv g _ => hv g.val g.property, fun hv g hg => hv ⟨g, hg⟩ (Subgroup.mem_top _)⟩
    change Nat.card (linear_fixed_submodule Y' τ ⧸ _) = 1
    let : Subsingleton (linear_fixed_submodule Y' τ) := hA ▸ inferInstanceAs
      (Subsingleton (⊥ : Submodule F (V ⧸ D)))
    exact Nat.card_unique
  · have hlt : Module.finrank F (V ⧸ D) < orderOf (p : ZMod q) := by
      have hLD : Module.finrank F L < Module.finrank F D :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne z.property.2.1 (Ne.symm he))
      have hLq := L.finrank_quotient_add_finrank
      have hDq := D.finrank_quotient_add_finrank
      dsimp [F] at hLD hLq hDq ⊢
      omega
    apply splitCoordinateMultiplicity_eq_one_of_quotient_action_eq_one
    exact pgroup_linear_action_eq_one_of_small_degree (hG.to_subgroup J) hc
      (prime_not_dvd_pow_sub_one_of_lt_order hlt) τ

/-- The active-line model gives the total-count comparison at exact
moving dimensions one and two, even with a noninvariant intersection. -/
theorem split_prime_power_total_comparison_at_first_active_dimension {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = orderOf (p : ZMod q)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let Q := V ⧸ L
  let S := linearSubspaceStabilizer ρ L
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro hz
    exact ((Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm)
      ((ZMod.natCast_eq_zero_iff p q).mp hz)
  have hm : 0 < orderOf (p : ZMod q) := (isUnit_iff_ne_zero.mpr hp0).isOfFinOrder.orderOf_pos
  have hd' : Module.finrank (ZMod p) Q < 2 * orderOf (p : ZMod q) := by
    change Module.finrank (ZMod p) (V ⧸ L) < _
    omega
  by_cases hsize : Nat.card (Submodule F Q) ≤ p ^ orderOf (p : ZMod q) + 1
  swap
  · let e : Q ≃ₗ[F] (Fin (orderOf (p : ZMod q)) → F) := LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; exact hd)
    have hC := Nat.card_congr (Submodule.orderIsoMapComap e).toEquiv
    obtain ⟨hcard, hcount⟩ :=
      split_prime_power_total_comparison_of_lt_two_order_of_capacity hG hc Y ρ L hL hi hd'
        (Or.inl (by rw [← hC]; exact le_of_not_ge hsize))
    exact ⟨Multiplicative Q × Multiplicative (Fin a → ZMod q), inferInstance, hcard, hcount⟩
  by_cases ha : ∃ J : Subgroup G, saturatedProjectionAction ρ L J ≠ 1
  swap
  · have hzero (J : Subgroup G) (_ : Y < J) : saturatedProjectionAction ρ L J = 1 :=
      not_not.mp fun ht => ha ⟨J, ht⟩
    obtain ⟨hcard, e, _⟩ :=
      split_prime_power_projected_comparison_of_no_active_projection Y ρ L hL hG hi hc hzero
    exact ⟨Multiplicative Q × Multiplicative (Fin a → ZMod q), inferInstance,
      hcard, Finite.card_le_of_embedding e⟩
  let N := invariantSpan ρ L
  let β := quotientModuleAction ρ N (invariantSpan_invariant ρ L)
  by_cases hβ : β = 1
  swap
  · by_cases hY : β.comp Y.subtype = 1
    · obtain ⟨D, _, hcard, e, _⟩ :=
        split_prime_power_comparison_of_globally_saturated_trivial_bottom
          Y ρ L hL hG hi hc hd' (Or.inl hd.le) hβ hY
      let : Finite D := Nat.finite_of_card_ne_zero (by rw [hcard]; exact B.index_ne_zero_of_finite)
      exact ⟨D, inferInstance, hcard, Finite.card_le_of_embedding e⟩
    · obtain ⟨hcard, e, _⟩ :=
        split_prime_power_comparison_of_exact_degree_active_bottom Y ρ L hL hG hi hc hd.le hY
      exact ⟨Multiplicative Q × Multiplicative (Fin a → ZMod q), inferInstance,
        hcard, Finite.card_le_of_embedding e⟩
  obtain ⟨J, hJ⟩ := ha
  have hst : S ≠ ⊤ := by
    intro hs
    have hLg (g : G) : ∀ v ∈ L, ρ g v ∈ L :=
      (show g ∈ S from hs.symm ▸ Subgroup.mem_top g).1
    have hN : N = L := le_antisymm (invariantSpan_le ρ le_rfl hLg) (le_invariantSpan ρ L)
    apply hJ
    apply (saturatedProjectionAction_eq_one_iff_of_invariant ρ L hLg J).mpr
    have hβ' := (quotient_action_eq_one_iff_sub_mem ρ N _).mp hβ
    have ht : quotientModuleAction ρ L hLg = 1 :=
      (quotient_action_eq_one_iff_sub_mem ρ L hLg).mpr (fun g v => hN ▸ hβ' g v)
    rw [ht]
    rfl
  have hYS : Y ≤ S := fun y hy => ⟨hL y hy, hL y⁻¹ (Y.inv_mem hy)⟩
  have hane : a ≠ 0 := by
    intro h
    have hy : Y = ⊤ := Subgroup.index_eq_one.mp (by simpa only [h, pow_zero] using hi)
    exact hst (top_unique (hy ▸ hYS))
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hane
  have hJS := (greatest_active_projection_at_exact_degree hG hc ρ L hd ⟨J, hJ⟩).2 J hJ
  let σ := ρ.comp J.subtype
  let hLj : ∀ g : J, ∀ v ∈ L, σ g v ∈ L := fun g => (hJS g.property).1
  let τ := quotientModuleAction σ L hLj
  have hMJ : invariantSpan σ L = L :=
    le_antisymm (invariantSpan_le σ le_rfl hLj) (le_invariantSpan σ L)
  have hτ : τ ≠ 1 := by
    intro ht
    apply hJ
    apply (quotient_action_eq_one_iff_sub_mem σ (invariantSpan σ L) _).mpr
    intro g v
    rw [hMJ]
    exact (quotient_action_eq_one_iff_sub_mem σ L hLj).mp ht g v
  obtain ⟨ψ, hψ⟩ := exists_prime_subaction (hG.to_subgroup J) τ hτ
  let T₀ := Multiplicative (Fin b → ZMod q)
  let T := Multiplicative ((Fin b → ZMod q) × ZMod q)
  let pr : T →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
        map_one' := rfl, map_mul' := fun _ _ => rfl }
  let α := ψ.comp pr
  let D := Multiplicative Q ⋊[linearActionMulAut α] T
  have hT : Nat.card T = q ^ (b + 1) := by
    change Nat.card ((Fin b → ZMod q) × ZMod q) = _
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card, pow_succ]
  have hTg : IsPGroup q T := IsPGroup.iff_card.mpr ⟨b + 1, hT⟩
  have hTe : Nat.card (Subgroup (Multiplicative (Fin (b + 1) → ZMod q))) = Nat.card (Subgroup T) := by
    let Fq := ZMod q
    have he : Module.finrank Fq (Fin (b + 1) → Fq) = Module.finrank Fq ((Fin b → Fq) × Fq) := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
    let e := (LinearEquiv.ofFinrankEq _ _ he).toAddEquiv.toMultiplicative
    exact Nat.card_congr (e.mapSubgroup).toEquiv
  have hn := card_unmarked_subgroups_le_card_active_projections (b := b) ψ hψ
  have hsource := split_interval_card_le_first_active_dimension_proper_stabilizer hG hc Y ρ L hL hi hd hsize hst
  dsimp only at hsource hn
  rw [hTe] at hsource
  have hcount := (hsource.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _)).trans
    (split_model_card_ge_of_active_projection_count hTg hc hT α hd hm hsize)
  refine ⟨D, inferInstance, ?_, hcount⟩
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hT,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, hi, htop, finrank_top]
  exact congrArg (· * q ^ (b + 1)) hQ

/-- Lift the first active dimension comparison through any chosen Sylow restriction. -/
theorem coprime_prime_power_total_comparison_at_first_active_dimension_of_sylow {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = orderOf (p : ZMod q))
    (P : Sylow q G) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_at_first_active_dimension P.isPGroup' hc Y ρ L hL hy hd
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- Lift the first active dimension comparison through Sylow restriction. -/
theorem coprime_prime_power_total_comparison_at_first_active_dimension {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = orderOf (p : ZMod q)) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let P : Sylow q G := Classical.choice inferInstance
  exact coprime_prime_power_total_comparison_at_first_active_dimension_of_sylow
    S B hi hc hd P

/-- For a coprime elementary abelian layer below twice the first active
dimension, the overgroups of the bottom are bounded in number by the
subgroups of a group of order exactly the bottom index. -/
theorem coprime_prime_power_total_comparison_below_twice_first_active_dimension {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q)) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let L : Submodule (ZMod p) V :=
    AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let d := Module.finrank (ZMod p) (V ⧸ L)
  let m := orderOf (p : ZMod q)
  change d < 2 * m at hd
  rcases lt_trichotomy d m with h | h | h
  · obtain ⟨D, _, hcard, e, _⟩ :=
      coprime_prime_power_comparison_of_small_degree S B hi hc
        (prime_not_dvd_pow_sub_one_of_lt_order h)
    let : Finite D := Nat.finite_of_card_ne_zero (by rw [hcard]; exact B.index_ne_zero_of_finite)
    exact ⟨D, inferInstance, hcard, Finite.card_le_of_embedding e⟩
  · exact coprime_prime_power_total_comparison_at_first_active_dimension S B hi hc h
  · exact coprime_prime_power_total_comparison_of_lt_two_order_of_capacity S B hi hc hd
      (Or.inr ⟨by omega, h⟩)

open Classical in
/-- In dimension four with two-dimensional moving blocks, only a fully
moving projection can exceed the coefficient subspace count. Such a
projection preserves the bottom intersection. -/
theorem split_projection_fiber_bound_of_two_dimensional_blocks_in_four {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod q) = 2)
    (J : Subgroup G) [Fintype (⊤ : Subgroup J)] :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let W := (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker
    (Module.finrank (ZMod p) W = 4 → J ≤ linearSubspaceStabilizer ρ L) ∧
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        (if Module.finrank (ZMod p) W = 4 then p ^ 4 + 1 + (p ^ 2 + 1) * p ^ 2
          else Nat.card (Submodule (ZMod p) (V ⧸ L))) := by
  let F := ZMod p
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule ⊤ τ
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hl : L ≤ M := le_invariantSpan σ L
  have hdim := finrank_quotient_le_of_le hl
  change Module.finrank F (V ⧸ M) ≤ Module.finrank F (V ⧸ L) at hdim
  have hw := (Submodule.finrank_le (R := F) W).trans hdim
  change Module.finrank F (V ⧸ L) = 4 at hd
  refine ⟨?_, ?_⟩
  · intro h
    change Module.finrank F W = 4 at h
    have hML : M = L := by
      have hMq := M.finrank_quotient_add_finrank
      have hLq := L.finrank_quotient_add_finrank
      change Module.finrank F (V ⧸ M) + Module.finrank F M = Module.finrank F V at hMq
      change Module.finrank F (V ⧸ L) + Module.finrank F L = Module.finrank F V at hLq
      have hh : Module.finrank F W ≤ Module.finrank F (V ⧸ M) := Submodule.finrank_le W
      have hf : Module.finrank F M ≤ Module.finrank F L := by omega
      exact (Submodule.eq_of_le_of_finrank_le hl hf).symm
    intro x hx
    have hInv (g : J) (v : V) (hv : v ∈ L) : ρ g.val v ∈ L :=
      hML ▸ invariantSpan_invariant σ L g v (hl hv)
    exact ⟨hInv ⟨x, hx⟩, hInv ⟨x⁻¹, J.inv_mem hx⟩⟩
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
  obtain ⟨k, hk⟩ := order_dvd_finrank_averaging_kernel (hG.to_subgroup J) τ hr
  change Module.finrank F W = orderOf (p : ZMod q) * k at hk
  rw [hm] at hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with h | h | h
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
    have h0 : Module.finrank F W ≠ 4 := by omega
    rw [if_neg h0]
    exact split_inactive_projection_coordinate_sum_le Y ρ L J hτ
  · have h2 : Module.finrank F W = 2 := by omega
    have hn : Module.finrank F W ≠ 4 := by omega
    rw [if_neg hn]
    exact split_one_block_projection_coordinate_sum_le_of_capacity hG hc Y ρ L J (by omega)
      (h2.trans hm.symm) (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, hd⟩))))
  · have h4 : Module.finrank F W = 4 := by omega
    rw [if_pos h4]
    have ha := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel (⊤ : Subgroup J) τ hr)
    change Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) at ha
    have ha0 : Module.finrank F A = 0 := by omega
    have hcA := card_submodule_le_rank_count_mul_pow (V := A) (p := p)
    change Nat.card (Submodule F A) ≤ (Module.finrank F A + 1) *
      p ^ (Module.finrank F A * (Module.finrank F A / 2)) at hcA
    rw [ha0] at hcA
    have hcA' : Nat.card (Submodule F A) ≤ 1 := hcA
    have hs := split_projection_coordinate_sum_le_of_two_moving_blocks hG hc Y ρ L J
      (by omega) (show Module.finrank F W = 2 * orderOf (p : ZMod q) by rw [hm]; exact h4)
    dsimp only at hs
    rw [hm] at hs
    exact hs.trans ((Nat.mul_le_mul_right _ hcA').trans (by rw [one_mul]))

open Classical in
set_option maxHeartbeats 1300000 in
/-- A proper bottom stabilizer gives a scalar-plane comparison when
its fibers have the scalar model's marked and unmarked bounds. -/
theorem split_prime_power_total_comparison_of_scalar_plane_and_proper_subgroup
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    {K : Type} [Field K] [Finite K] [Algebra (ZMod p) K]
    {d : ℕ} (hK : Module.finrank (ZMod p) K = d)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2 * d)
    (ψ : Multiplicative (ZMod q) →* Kˣ) (hψ : Function.Injective ψ)
    (S : Subgroup G) (hYS : Y ≤ S) (hst : S ≠ ⊤)
    (hb : ∀ J : Subgroup G, let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
      let n₀ := p ^ (2 * d) + 1 + (p ^ d + 1) * p ^ d
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        (if J ≤ S then max C n₀ else C)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let Q := V ⧸ L
  let C := Nat.card (Submodule F Q)
  let n₀ := p ^ (2 * d) + 1 + (p ^ d + 1) * p ^ d
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  by_cases hsize : C ≤ n₀
  swap
  · have hbound (J : Subgroup G) :
        Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤ C := by
      exact (hb J).trans (by rw [max_eq_left (le_of_not_ge hsize)]; split <;> rfl)
    obtain ⟨hcard, hcount⟩ :=
      split_prime_power_total_comparison_of_projection_bounds Y ρ L hL hi hbound
    exact ⟨Multiplicative Q × Multiplicative (Fin a → ZMod q), inferInstance, hcard, hcount⟩
  have ha : a ≠ 0 := by
    intro he
    have ht : Y = ⊤ := Subgroup.index_eq_one.mp (by simpa only [he, pow_zero] using hi)
    exact hst (top_unique (ht ▸ hYS))
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  have hbound (J : Subgroup G) :
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        (if J ≤ S then n₀ else C) := by
    exact (hb J).trans_eq (by rw [max_eq_right hsize])
  have hsource :=
    split_interval_card_le_of_proper_subgroup_projection_bounds Y ρ L hL hi hsize S hYS hst hbound
  let V' := K × K
  let T := Multiplicative ((Fin b → ZMod q) × ZMod q)
  let pr : T →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
        map_one' := rfl, map_mul' := fun _ _ => rfl }
  let χ := ψ.comp pr
  let α := (extensionFieldUnitAction F K V').comp χ
  let D := Multiplicative V' ⋊[linearActionMulAut α] T
  have hT : Nat.card T = q ^ (b + 1) := by
    change Nat.card ((Fin b → ZMod q) × ZMod q) = _
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card, pow_succ]
  have hTe : Nat.card (Subgroup (Multiplicative (Fin (b + 1) → ZMod q))) = Nat.card (Subgroup T) := by
    let Fq := ZMod q
    have he : Module.finrank Fq (Fin (b + 1) → Fq) = Module.finrank Fq ((Fin b → Fq) × Fq) := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
    let e := (LinearEquiv.ofFinrankEq _ _ he).toAddEquiv.toMultiplicative
    exact Nat.card_congr (e.mapSubgroup).toEquiv
  have hV' : Module.finrank F V' = 2 * d := by
    change Module.finrank F (K × K) = 2 * d
    rw [Module.finrank_prod, hK, two_mul]
  let e : Q ≃ₗ[F] V' := LinearEquiv.ofFinrankEq _ _ (hd.trans hV'.symm)
  have hCe : Nat.card (Submodule (ZMod p) (V ⧸ L)) = Nat.card (Submodule F V') :=
    Nat.card_congr (Submodule.orderIsoMapComap e).toEquiv
  have hn := card_unmarked_subgroups_le_card_active_projections (b := b) ψ hψ
  dsimp only at hsource hn
  rw [hTe, hCe] at hsource
  have hsize' : Nat.card (Submodule F V') ≤ n₀ :=
    hCe ▸ (show Nat.card (Submodule (ZMod p) (V ⧸ L)) ≤ n₀ from hsize)
  have hcount := (hsource.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _)).trans
    (scalar_plane_model_card_ge_of_active_projection_count hc hT hK χ hsize')
  let eu : ULift.{u} D ≃* D := MulEquiv.ulift
  refine ⟨ULift.{u} D, inferInstance, ?_, hcount.trans_eq (Nat.card_congr eu.mapSubgroup.toEquiv).symm⟩
  rw [Nat.card_congr eu.toEquiv]
  let : Fintype Q := Fintype.ofFinite _
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hT,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, hi, htop, finrank_top]
  exact congrArg (· * q ^ (b + 1)) ((Nat.card_congr e.toEquiv).symm.trans hQ)

open Classical in
theorem split_prime_power_total_comparison_of_scalar_plane_and_proper_stabilizer
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    {K : Type} [Field K] [Finite K] [Algebra (ZMod p) K]
    {d : ℕ} (hK : Module.finrank (ZMod p) K = d)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2 * d)
    (ψ : Multiplicative (ZMod q) →* Kˣ) (hψ : Function.Injective ψ)
    (hst : linearSubspaceStabilizer ρ L ≠ ⊤)
    (hb : ∀ J : Subgroup G, let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
      let n₀ := p ^ (2 * d) + 1 + (p ^ d + 1) * p ^ d
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        (if J ≤ linearSubspaceStabilizer ρ L then max C n₀ else C)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) :=
  split_prime_power_total_comparison_of_scalar_plane_and_proper_subgroup hc Y ρ L hL hi hK hd ψ hψ
    (linearSubspaceStabilizer ρ L) (fun y hy => ⟨hL y hy, hL y⁻¹ (Y.inv_mem hy)⟩) hst hb

theorem split_prime_power_total_comparison_four_of_two_dimensional_blocks_of_proper_stabilizer
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod q) = 2)
    (hst : linearSubspaceStabilizer ρ L ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_degree_two_scalar_model_character hm
  refine split_prime_power_total_comparison_of_scalar_plane_and_proper_stabilizer hc Y ρ L hL hi
    (GaloisField.finrank p (by decide : 2 ≠ 0)) hd ψ hψ hst ?_
  intro J
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  obtain ⟨hJ, hcount⟩ := split_projection_fiber_bound_of_two_dimensional_blocks_in_four
    hG hc Y ρ L hL hi hd hm J
  refine hcount.trans ?_
  split
  · rename_i h
    rw [if_pos (hJ h)]
    exact le_max_right _ _
  · split <;> first | exact le_max_left _ _ | rfl

open Classical in
/-- In dimension two with one-dimensional blocks, a projection outside
the bottom stabilizer has at most the coefficient subspace count. -/
theorem split_projection_fiber_bound_of_one_dimensional_blocks_in_two {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod q) = 1)
    (J : Subgroup G) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
    let n₀ := p ^ 2 + 1 + (p + 1) * p
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      (if J ≤ linearSubspaceStabilizer ρ L then max C n₀ else C) := by
  let F := ZMod p
  let Q := V ⧸ L
  let C := Nat.card (Submodule F Q)
  let n₀ := p ^ 2 + 1 + (p + 1) * p
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule ⊤ τ
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  have hl : L ≤ M := le_invariantSpan σ L
  have hdim := finrank_quotient_le_of_le hl
  change Module.finrank F (V ⧸ M) ≤ Module.finrank F Q at hdim
  change Module.finrank F Q = 2 at hd
  have hw : Module.finrank F W ≤ Module.finrank F (V ⧸ M) := Submodule.finrank_le W
  have hs (h : ¬ J ≤ linearSubspaceStabilizer ρ L) : Module.finrank F (V ⧸ M) ≤ 1 := by
    have hne : L ≠ M := by
      intro he
      apply h
      intro g hg
      have hh (g : J) : ∀ v ∈ L, ρ g.val v ∈ L :=
        fun v hv => he.symm ▸ invariantSpan_invariant σ L g v (hl hv)
      exact ⟨hh ⟨g, hg⟩, hh ⟨g⁻¹, J.inv_mem hg⟩⟩
    have hlt : Module.finrank F L < Module.finrank F M :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl hne)
    have hLq := L.finrank_quotient_add_finrank
    have hMq := M.finrank_quotient_add_finrank
    change Module.finrank F Q + Module.finrank F L = Module.finrank F V at hLq
    change Module.finrank F (V ⧸ M) + Module.finrank F M = Module.finrank F V at hMq
    omega
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  obtain ⟨k, hk⟩ := order_dvd_finrank_averaging_kernel (hG.to_subgroup J) τ hr
  change Module.finrank F W = orderOf (p : ZMod q) * k at hk
  rw [hm, one_mul] at hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have hf := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
  change Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) at hf
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
  rcases hcases with h | h | h
  · have hW : W = ⊥ := Submodule.finrank_eq_zero.mp (hk.trans h)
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
    exact (split_inactive_projection_coordinate_sum_le Y ρ L J hτ).trans
      (by split <;> first | exact le_max_left _ _ | rfl)
  · have hs₁ := split_one_block_projection_coordinate_sum_le hG hc Y ρ L J (by omega)
      ((hk.trans h).trans hm.symm)
    change _ ≤ Nat.card (Submodule F A) * (p ^ orderOf (p : ZMod q) + 1) at hs₁
    rw [hm, pow_one] at hs₁
    refine hs₁.trans ?_
    by_cases hJ : J ≤ linearSubspaceStabilizer ρ L
    · rw [if_pos hJ]
      have hA : Module.finrank F A ≤ 1 := by omega
      refine ((Nat.mul_le_mul_right _ (card_submodule_le_two_of_finrank_le_one hA)).trans ?_).trans
        (le_max_right C n₀)
      change 2 * (p + 1) ≤ n₀
      dsimp [n₀]
      nlinarith [(Fact.out : p.Prime).two_le]
    · rw [if_neg hJ]
      have hA : Module.finrank F A = 0 := by have := hs hJ; omega
      have hcard := card_submodule_le_rank_count_mul_pow (V := A) (p := p)
      change Nat.card (Submodule F A) ≤ (Module.finrank F A + 1) *
        p ^ (Module.finrank F A * (Module.finrank F A / 2)) at hcard
      rw [hA] at hcard
      refine ((Nat.mul_le_mul_right _ hcard).trans ?_).trans
        (prime_add_three_le_card_submodules_finrank_two hd)
      change 1 * (p + 1) ≤ p + 3
      omega
  · have hJ : J ≤ linearSubspaceStabilizer ρ L := by
      by_contra hn
      have := hs hn
      omega
    rw [if_pos hJ]
    have hA : Module.finrank F A = 0 := by omega
    have hcard := card_submodule_le_rank_count_mul_pow (V := A) (p := p)
    change Nat.card (Submodule F A) ≤ (Module.finrank F A + 1) *
      p ^ (Module.finrank F A * (Module.finrank F A / 2)) at hcard
    rw [hA] at hcard
    have hs₂ := split_projection_coordinate_sum_le_of_two_moving_blocks hG hc Y ρ L J (by omega)
      (show Module.finrank F W = 2 * orderOf (p : ZMod q) by rw [hm]; omega)
    dsimp only at hs₂
    rw [hm] at hs₂
    refine (hs₂.trans ((Nat.mul_le_mul_right _ hcard).trans ?_)).trans (le_max_right C n₀)
    change 1 * (p ^ (2 * 1) + 1 + (p ^ 1 + 1) * p ^ 1) ≤ n₀
    rw [one_mul, pow_one]

/-- At relative dimension two and order one, a proper bottom stabilizer
admits the scalar-plane comparison over the prime field. -/
theorem split_prime_power_total_comparison_two_of_one_dimensional_blocks_of_proper_stabilizer
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod q) = 1)
    (hst : linearSubspaceStabilizer ρ L ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  refine split_prime_power_total_comparison_of_scalar_plane_and_proper_stabilizer hc Y ρ L hL hi
    (Module.finrank_self (ZMod p)) hd ψ hψ hst ?_
  simpa only [pow_one] using split_projection_fiber_bound_of_one_dimensional_blocks_in_two
    hG hc Y ρ L hL hi hd hm

/-- The proper-stabilizer dimension-four comparison lifts through a
Sylow restriction with the indicated stabilizer. -/
theorem coprime_prime_power_total_comparison_four_of_two_dimensional_blocks_of_proper_stabilizer
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hm : orderOf (p : ZMod q) = 2) (P : Sylow q G)
    (hst :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      linearSubspaceStabilizer ρ L ≠ ⊤) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_four_of_two_dimensional_blocks_of_proper_stabilizer
      P.isPGroup' hc Y ρ L hL hy hd hm hst
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- The proper-stabilizer dimension-two comparison lifts through a
Sylow restriction with the indicated stabilizer. -/
theorem coprime_prime_power_total_comparison_two_of_one_dimensional_blocks_of_proper_stabilizer
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 2)
    (hm : orderOf (p : ZMod q) = 1) (P : Sylow q G)
    (hst :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      linearSubspaceStabilizer ρ L ≠ ⊤) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_two_of_one_dimensional_blocks_of_proper_stabilizer
      P.isPGroup' hc Y ρ L hL hy hd hm hst
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- For an invariant bottom intersection, passing to the locally
saturated coefficient quotient preserves the projected fixed dimension. -/
theorem finrank_fixed_saturated_eq_of_invariant {G V : Type*}
    [Group G] [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (J : Subgroup G) :
    Module.finrank (ZMod p) (linear_fixed_submodule ⊤ (saturatedProjectionAction ρ L J)) =
      Module.finrank (ZMod p) (linear_fixed_submodule J (quotientModuleAction ρ L hL)) := by
  let F := ZMod p
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let α := saturatedProjectionAction ρ L J
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule ⊤ α
  let B := linear_fixed_submodule J β
  have hLM : L ≤ M := le_invariantSpan σ L
  have hML : M = L := le_antisymm (invariantSpan_le σ le_rfl (fun g => hL g.val)) hLM
  let f := L.mapQ M LinearMap.id hLM
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    change (L.mapQ M LinearMap.id hLM).ker = ⊥
    rw [Submodule.ker_mapQ, Submodule.comap_id, hML]
    apply bot_unique
    rintro _ ⟨v, hv, rfl⟩
    rw [← Submodule.ker_mkQ L] at hv
    simpa only [Submodule.mem_bot] using LinearMap.mem_ker.mp hv
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨v, rfl⟩ := M.mkQ_surjective x
    exact ⟨L.mkQ v, rfl⟩
  let e := LinearEquiv.ofBijective f ⟨hf, hs⟩
  have he (g : J) (v : V ⧸ L) : e (β g.val v) = α g (e v) := by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective v
    rfl
  have hmap : B.map e.toLinearMap = A := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      intro g _
      change α g (e v) = e v
      rw [← he, hv g.val g.property]
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      intro g hg
      apply e.injective
      rw [he ⟨g, hg⟩, e.apply_symm_apply]
      exact hx ⟨g, hg⟩ (Subgroup.mem_top _)
  change Module.finrank F A = Module.finrank F B
  rw [← hmap, LinearEquiv.finrank_map_eq]

open Classical in
/-- Sum pointwise fiber bounds over the subgroups containing the bottom projection. -/
theorem split_interval_card_le_sum_of_projection_weights {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L)
    (w : {J : Subgroup G // Y ≤ J} → ℕ)
    (hb : ∀ J : {J : Subgroup G // Y ≤ J}, let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J.val} ≤ w J) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let I := {J : Subgroup G // Y ≤ J}
    let _ : Fintype I := Fintype.ofFinite _
    Nat.card {K : Subgroup E // B ≤ K} ≤ ∑ J : I, w J := by
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let I := {J : Subgroup G // Y ≤ J}
  let Z := {K : Subgroup E // B ≤ K}
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype I := Fintype.ofFinite _
  let f (K : Z) : I := ⟨K.val.map SemidirectProduct.rightHom, (splitIntervalCoordinates Y ρ L hL K).property.1⟩
  have hh (J : I) : Nat.card {K // f K = J} ≤ w J := by
    let e : {K // f K = J} ≃ {K : Z // K.val.map SemidirectProduct.rightHom = J.val} :=
      Equiv.subtypeEquivRight (fun K => ⟨fun h => congrArg Subtype.val h,
        fun h => Subtype.ext (show (f K).val = J.val from h)⟩)
    rw [Nat.card_congr e]
    exact hb J
  change Nat.card Z ≤ _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  exact Finset.sum_le_sum (fun j _ => hh j)

open Classical in
/-- Count a source interval by one common fiber bound and a supplement
for each marked projected subgroup. -/
theorem split_interval_card_le_of_marked_projection_bounds {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (P : Subgroup G → Prop)
    (C n : ℕ)
    (hb : ∀ J : Subgroup G, let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        C + (if P J then n else 0)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let I := {J : Subgroup G // Y ≤ J}
    Nat.card {K : Subgroup E // B ≤ K} ≤ C * Nat.card I + n * Nat.card {J : I // P J.val} := by
  let I := {J : Subgroup G // Y ≤ J}
  let : Fintype I := Fintype.ofFinite _
  let : Fintype {J : I // P J.val} := Fintype.ofFinite _
  have hh := split_interval_card_le_sum_of_projection_weights Y ρ L hL
    (fun J : I => C + if P J.val then n else 0) (fun J => hb J.val)
  calc
    _ ≤ ∑ J : I, (C + if P J.val then n else 0) := hh
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hI : Fintype.card {J : I // P J.val} = (Finset.univ.filter (fun j : I => P j.val)).card :=
        Fintype.card_subtype _
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hI, Nat.card_eq_fintype_card,
        Nat.cast_id, Nat.mul_comm]
      rfl

set_option maxHeartbeats 1300000 in
/-- The scalar-plane model realizes the marked bound for a cyclic character
whose kernel contains the bottom projection. -/
theorem split_prime_power_total_comparison_of_scalar_plane_and_marked_character
    {G V : Type u} {K : Type} {A : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    [Field K] [Finite K] [Group A] [Finite A] [IsCyclic A] [Nontrivial A]
    {p q a d : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V] [Algebra (ZMod p) K]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (K × K)) (hK : Module.finrank (ZMod p) K = d)
    (ψ : Multiplicative (ZMod q) →* Kˣ) (hψ : Function.Injective ψ)
    (χ : G →* A) (hχsurj : Function.Surjective χ) (hYχ : Y ≤ χ.ker)
    (hsize : Nat.card (Submodule (ZMod p) (V ⧸ L)) ≤ p ^ (2*d) + 1 + (p ^ d + 1) * p ^ d)
    (hsource : let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      let I := {J : Subgroup G // Y ≤ J}
      let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
      let n₀ := p ^ (2*d) + 1 + (p ^ d + 1) * p ^ d
      Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card I + (n₀ - C) *
        Nat.card {J : I // ¬ J.val ≤ χ.ker}) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let I := {J : Subgroup G // Y ≤ J}
  let C := Nat.card (Submodule F Q)
  let n₀ := p ^ (2*d) + 1 + (p ^ d + 1) * p ^ d
  let P (J : Subgroup G) := ¬ J ≤ χ.ker
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  have ha : a ≠ 0 := by
    intro he
    have ht : Y = ⊤ := Subgroup.index_eq_one.mp (by simpa only [he, pow_zero] using hi)
    have hsub : (⊤ : Subgroup G) ≤ χ.ker := ht ▸ hYχ
    obtain ⟨x, hx⟩ := exists_ne (1 : A)
    obtain ⟨g, rfl⟩ := hχsurj x
    exact hx (MonoidHom.mem_ker.mp (hsub (Subgroup.mem_top g)))
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  obtain ⟨i, hiMark⟩ := cyclic_character_projection_embedding hG χ hχsurj Y hYχ hi
  let T := Multiplicative ((Fin b → ZMod q) × ZMod q)
  let c : Submodule (ZMod q) ((Fin b → ZMod q) × ZMod q) ≃ Subgroup T :=
    (AddSubgroup.toZModSubmodule q).symm.toEquiv.trans AddSubgroup.toSubgroup.toEquiv
  let ι := i.trans c.toEmbedding
  let pr : T →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
        map_one' := rfl, map_mul' := fun _ _ => rfl }
  let γ := ψ.comp pr
  let α := (extensionFieldUnitAction F K (K × K)).comp γ
  let D := Multiplicative (K × K) ⋊[linearActionMulAut α] T
  have hmark (J : I) (hJ : P J.val) : γ.comp (ι J).subtype ≠ 1 := by
    intro hh
    apply hJ
    apply (hiMark J).2.mp
    intro x hx
    have hx' : Multiplicative.ofAdd x ∈ ι J := hx
    have heq := DFunLike.congr_fun hh (⟨Multiplicative.ofAdd x, hx'⟩ : ι J)
    change ψ (Multiplicative.ofAdd x.2) = 1 at heq
    exact LinearMap.mem_ker.mpr (show x.2 = 0 from hψ (heq.trans (map_one ψ).symm))
  let η (J : {J : I // P J.val}) : {U : Subgroup T // γ.comp U.subtype ≠ 1} :=
    ⟨ι J.val, hmark J.val J.property⟩
  have hi₀ := Nat.card_le_card_of_injective η
    (fun _ _ h => Subtype.ext (ι.injective (congrArg Subtype.val h)))
  have hi₁ := Finite.card_le_of_embedding ι
  have hT : Nat.card T = q ^ (b + 1) := by
    change Nat.card ((Fin b → ZMod q) × ZMod q) = _
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card, pow_succ]
  have hCe : C = Nat.card (Submodule F (K × K)) :=
    Nat.card_congr (Submodule.orderIsoMapComap e).toEquiv
  have hsize' : Nat.card (Submodule F (K × K)) ≤ n₀ := hCe ▸ hsize
  change Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card I + (n₀ - C) * Nat.card {J : I // P J.val} at hsource
  rw [hCe] at hsource
  have hcount := (hsource.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hi₁) (Nat.mul_le_mul_left _ hi₀))).trans
    (scalar_plane_model_card_ge_of_active_projection_count hc hT hK γ hsize')
  let eu : ULift.{u} D ≃* D := MulEquiv.ulift
  refine ⟨ULift.{u} D, inferInstance, ?_, hcount.trans_eq (Nat.card_congr eu.mapSubgroup.toEquiv).symm⟩
  rw [Nat.card_congr eu.toEquiv]
  let : Fintype Q := Fintype.ofFinite _
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hT,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, show Y.index = q ^ (b + 1) from hi, htop, finrank_top]
  exact congrArg (· * q ^ (b + 1)) ((Nat.card_congr e.toEquiv).symm.trans hQ)

set_option maxHeartbeats 1300000 in
/-- In dimension four with invariant bottom intersection and trivial
projected bottom action, one scalar character detects every fully moving
projection and the marked scalar-plane model bounds the total count. -/
theorem split_prime_power_total_comparison_four_of_invariant_trivial_bottom
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod q) = 2)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let K := GaloisField p 2
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let I := {J : Subgroup G // Y ≤ J}
  let C := Nat.card (Submodule F Q)
  let n₀ := p ^ 4 + 1 + (p ^ 2 + 1) * p ^ 2
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨e, χ₁, χ₂, he⟩ := exists_two_scalar_characters_of_four_dimensional_action hG hc hd hm β
  let χ := χ₁.rangeRestrict
  have hYχ : Y ≤ χ.ker := by
    intro g hg
    apply Subtype.ext
    have hh := he g (e.symm (1, 0))
    have hg' : β g = 1 := DFunLike.congr_fun hY (⟨g, hg⟩ : Y)
    rw [hg'] at hh
    change e (e.symm (1, 0)) =
      ((χ₁ g : K) * (e (e.symm (1, 0))).1, (χ₂ g : K) * (e (e.symm (1, 0))).2) at hh
    rw [e.apply_symm_apply] at hh
    apply Units.ext
    exact (mul_one _).symm.trans (congrArg Prod.fst hh).symm
  let P (J : Subgroup G) := ¬ J ≤ χ.ker
  have hbound (J : Subgroup G) :
      Nat.card {U : {U : Subgroup E // B ≤ U} // U.val.map SemidirectProduct.rightHom = J} ≤
        (if P J then max C n₀ else C) := by
    let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    obtain ⟨_, hb⟩ := split_projection_fiber_bound_of_two_dimensional_blocks_in_four
      hG hc Y ρ L (fun g _ => hL g) hi hd hm J
    refine hb.trans ?_
    by_cases h : P J
    · rw [if_pos h]
      split
      · exact le_max_right _ _
      · exact le_max_left _ _
    · rw [if_neg h]
      have hJ : χ₁.comp J.subtype = 1 := by
        apply MonoidHom.ext
        intro g
        change χ₁ g.val = 1
        exact congrArg Subtype.val (MonoidHom.mem_ker.mp (not_not.mp h g.property))
      have hf := two_le_finrank_fixed_of_trivial_first_scalar_character β J e χ₁ χ₂ he hJ
      rw [← finrank_fixed_saturated_eq_of_invariant ρ L hL J] at hf
      let M := invariantSpan (ρ.comp J.subtype) L
      let τ := saturatedProjectionAction ρ L J
      let W := (subgroup_average (⊤ : Subgroup J) τ).ker
      let A := linear_fixed_submodule ⊤ τ
      let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
      have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
      have hh := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
      have hd' := finrank_quotient_le_of_le (le_invariantSpan (ρ.comp J.subtype) L)
      change Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) at hh
      change 2 ≤ Module.finrank F A at hf
      change Module.finrank F (V ⧸ M) ≤ Module.finrank F Q at hd'
      change Module.finrank F Q = 4 at hd
      have hw : Module.finrank F W ≠ 4 := by omega
      rw [if_neg hw]
  by_cases hsize : C ≤ n₀
  swap
  · have hh (J : Subgroup G) :
        Nat.card {U : {U : Subgroup E // B ≤ U} // U.val.map SemidirectProduct.rightHom = J} ≤ C :=
      (hbound J).trans (by rw [max_eq_left (le_of_not_ge hsize)]; split <;> rfl)
    obtain ⟨hcard, hcount⟩ :=
      split_prime_power_total_comparison_of_projection_bounds Y ρ L (fun g _ => hL g) hi hh
    exact ⟨Multiplicative Q × Multiplicative (Fin a → ZMod q), inferInstance, hcard, hcount⟩
  by_cases hχ : χ₁ = 1
  · have hh (J : Subgroup G) :
        Nat.card {U : {U : Subgroup E // B ≤ U} // U.val.map SemidirectProduct.rightHom = J} ≤ C := by
      have hJ : ¬ P J := by
        intro h
        apply h
        intro g _
        apply Subtype.ext
        exact DFunLike.congr_fun hχ g
      exact (hbound J).trans_eq (if_neg hJ)
    obtain ⟨hcard, hcount⟩ :=
      split_prime_power_total_comparison_of_projection_bounds Y ρ L (fun g _ => hL g) hi hh
    exact ⟨Multiplicative Q × Multiplicative (Fin a → ZMod q), inferInstance, hcard, hcount⟩
  let : Nontrivial χ₁.range := by
    by_contra! h
    apply hχ
    apply MonoidHom.ext
    intro g
    exact congrArg Subtype.val (Subsingleton.elim (χ g) 1)
  have hsource := split_interval_card_le_of_marked_projection_bounds Y ρ L (fun g _ => hL g)
    P C (n₀ - C) (fun J => (hbound J).trans_eq (by
      rw [max_eq_right hsize]
      split <;> omega))
  obtain ⟨ψ, hψ⟩ := exists_degree_two_scalar_model_character hm
  exact split_prime_power_total_comparison_of_scalar_plane_and_marked_character hG hc Y ρ L
    (fun g _ => hL g) hi e (GaloisField.finrank p (by decide)) ψ hψ χ
    χ₁.rangeRestrict_surjective hYχ hsize hsource

/-- Lift the invariant-intersection, trivial-bottom dimension-four
comparison through the chosen Sylow restriction. -/
theorem coprime_prime_power_total_comparison_four_of_invariant_trivial_bottom
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hm : orderOf (p : ZMod q) = 2) (P : Sylow q G)
    (hdata :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
      ∃ hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L, (quotientModuleAction ρ L hL).comp Y.subtype = 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hLg, hY⟩ := hdata
  obtain ⟨_, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_four_of_invariant_trivial_bottom P.isPGroup' hc Y ρ L hLg hy hd hm hY
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- A nontrivial projected bottom action leaves at most two fixed
dimensions in the four-dimensional coefficient quotient. -/
theorem finrank_fixed_le_two_of_order_two_active_action {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (hd : Module.finrank (ZMod p) V = 4)
    (hm : orderOf (p : ZMod q) = 2) (hY : ρ.comp Y.subtype ≠ 1) :
    Module.finrank (ZMod p) (linear_fixed_submodule Y ρ) ≤ 2 := by
  let F := ZMod p
  let τ := ρ.comp Y.subtype
  let : Fintype (⊤ : Subgroup Y) := Fintype.ofFinite _
  let W := (subgroup_average (⊤ : Subgroup Y) τ).ker
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup Y) hc (⊤ : Subgroup Y)
  have hn : Module.finrank F W ≠ 0 := by
    intro he
    have hker := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
    have hfix (v : V) : subgroup_average (⊤ : Subgroup Y) τ v = v :=
      hker (subgroup_average_eq_self_of_fixed _ τ hr _ (subgroup_average_fixed _ τ v))
    apply hY
    ext g v
    change τ g v = v
    have hh := subgroup_average_fixed (⊤ : Subgroup Y) τ v ⟨g, Subgroup.mem_top g⟩
    change τ g (subgroup_average (⊤ : Subgroup Y) τ v) =
      subgroup_average (⊤ : Subgroup Y) τ v at hh
    rwa [hfix] at hh
  have hw := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    (order_dvd_finrank_averaging_kernel (hG.to_subgroup Y) τ hr)
  change orderOf (p : ZMod q) ≤ Module.finrank F W at hw
  have hf := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
  change Module.finrank F (linear_fixed_submodule ⊤ τ) + Module.finrank F W = Module.finrank F V at hf
  have he : linear_fixed_submodule ⊤ τ = linear_fixed_submodule Y ρ := by
    ext v
    exact ⟨fun h g hg => h ⟨g, hg⟩ (Subgroup.mem_top _), fun h g _ => h g.val g.property⟩
  rw [he] at hf
  change Module.finrank F (linear_fixed_submodule Y ρ) ≤ 2
  change Module.finrank F V = 4 at hd
  omega

/-- At the bottom kernel intersection, the relative section count is
bounded by the size of the projected bottom's fixed space. -/
theorem splitCoordinateMultiplicity_le_card_bottom_fixed_of_invariant {G V : Type*}
    [Group G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (z : SplitIntervalCoordinates Y ρ L)
    (hz : z.val.2 = L) :
    splitCoordinateMultiplicity Y ρ L z ≤ Nat.card (linear_fixed_submodule Y (quotientModuleAction ρ L hL)) := by
  obtain ⟨⟨J, D⟩, h⟩ := z
  change D = L at hz
  subst D
  let σ := ρ.comp J.subtype
  let α := quotientModuleAction σ L (fun g => hL g.val)
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule (Y.subgroupOf J) α
  let U := (linear_fixed_submodule ⊤ α).comap A.subtype
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have he (g : J) : α g = β g.val := by
    ext v
    obtain ⟨x, rfl⟩ := L.mkQ_surjective v
    rfl
  have hA : A = linear_fixed_submodule Y β := by
    ext v
    constructor
    · intro hv g hg
      have hh := hv ⟨g, h.1 hg⟩ hg
      rwa [he] at hh
    · intro hv g hg
      rw [he]
      exact hv g.val hg
  change Nat.card (A ⧸ U) ≤ _
  exact (Nat.card_le_card_of_surjective U.mkQ U.mkQ_surjective).trans_eq
    (congrArg (fun D : Submodule (ZMod p) (V ⧸ L) => Nat.card D) hA)

/-- With nontrivial projected bottom action, the invariant-intersection
case in dimension four fits the elementary direct product. -/
theorem split_prime_power_total_comparison_four_of_invariant_active_bottom
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod q) = 2)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let A₀ := linear_fixed_submodule Y (quotientModuleAction ρ L hL)
  have hA₀ : Nat.card A₀ ≤ p ^ 2 := by
    let : Fintype A₀ := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (finrank_fixed_le_two_of_order_two_active_action hG hc Y (quotientModuleAction ρ L hL) hd hm hY)
  refine split_prime_power_total_comparison_of_projection_bounds Y ρ L (fun g _ => hL g) hi ?_
  intro J
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Fintype T := Fintype.ofFinite _
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule ⊤ τ
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  have hLM : L ≤ M := le_invariantSpan σ L
  have hML : M = L := le_antisymm (invariantSpan_le σ le_rfl (fun g => hL g.val)) hLM
  obtain ⟨_, hb⟩ := split_projection_fiber_bound_of_two_dimensional_blocks_in_four
    hG hc Y ρ L (fun g _ => hL g) hi hd hm J
  by_cases hw : Module.finrank F W = 4
  swap
  · exact hb.trans_eq (if_neg hw)
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hh := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
  change Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) at hh
  rw [hw, hML, hd] at hh
  have ha : Module.finrank F A = 0 := by omega
  have hcard := card_submodule_le_rank_count_mul_pow (V := A) (p := p)
  change Nat.card (Submodule F A) ≤ (Module.finrank F A + 1) *
    p ^ (Module.finrank F A * (Module.finrank F A / 2)) at hcard
  rw [ha] at hcard
  have hcard' : Nat.card (Submodule F A) ≤ 1 := hcard
  have hW : W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change Module.finrank F W = Module.finrank F (V ⧸ M)
    rw [hw, hML, hd]
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
  have hzero (z : T) (hz : z.val.val.2.map M.mkQ ⊓ W = ⊥) :
      splitCoordinateMultiplicity Y ρ L z.val ≤ p ^ 2 := by
    rw [hW, inf_top_eq] at hz
    have hD : M ≤ z.val.val.2 := invariantSpan_le σ z.val.property.2.1
      (fun g v hv => z.val.property.2.2 g.val (z.property.symm ▸ g.property) v hv)
    have he := congrArg (fun U : Submodule F (V ⧸ M) => U.comap M.mkQ) hz
    rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hD,
      Submodule.comap_bot, Submodule.ker_mkQ, hML] at he
    exact (splitCoordinateMultiplicity_le_card_bottom_fixed_of_invariant Y ρ L hL z.val he).trans hA₀
  have hs := split_projection_coordinate_sum_le_of_two_moving_blocks_of_zero_bound
    hG hc Y ρ L J (by omega) (show Module.finrank F W = 2 * orderOf (p : ZMod q) by rw [hm]; exact hw)
    (p ^ 2) hzero
  dsimp only at hs
  rw [hm] at hs
  have hg := two_graph_ranks_add_two_le_card_submodules (V := Q) (p := p) (k := 1) (l := 2)
    (by decide) (by decide) (show 2 < Module.finrank (ZMod p) Q by rw [show Module.finrank (ZMod p) Q = 4 from hd]; decide)
  rw [show Module.finrank (ZMod p) Q = 4 from hd] at hg
  change p ^ 3 + p ^ 4 + 2 ≤ Nat.card (Submodule F Q) at hg
  have hp := (Fact.out : p.Prime).two_le
  have hp₃ : 2 * p ^ 2 ≤ p ^ 3 := by
    rw [show p ^ 3 = p * p ^ 2 from pow_succ' _ _]
    exact Nat.mul_le_mul_right _ hp
  have hsum : p ^ 2 + 1 + (p ^ 2 + 1) * p ^ 2 = p ^ 4 + 2 * p ^ 2 + 1 := by ring
  exact hs.trans (((Nat.mul_le_mul_right _ hcard').trans (by rw [one_mul, hsum]; omega)).trans hg)

/-- Dimension four for order-two blocks, with no restriction on the
bottom intersection or its projected action. -/
theorem split_prime_power_total_comparison_four_of_two_dimensional_blocks
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod q) = 2) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  by_cases hst : linearSubspaceStabilizer ρ L = ⊤
  swap
  · exact split_prime_power_total_comparison_four_of_two_dimensional_blocks_of_proper_stabilizer
      hG hc Y ρ L hL hi hd hm hst
  have hLg (g : G) : ∀ v ∈ L, ρ g v ∈ L :=
    (show g ∈ linearSubspaceStabilizer ρ L from hst.symm ▸ Subgroup.mem_top g).1
  by_cases hY : (quotientModuleAction ρ L hLg).comp Y.subtype = 1
  · exact split_prime_power_total_comparison_four_of_invariant_trivial_bottom
      hG hc Y ρ L hLg hi hd hm hY
  · obtain ⟨hcard, hcount⟩ :=
      split_prime_power_total_comparison_four_of_invariant_active_bottom
        hG hc Y ρ L hLg hi hd hm hY
    exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance, hcard, hcount⟩

/-- Dimension four for order-two blocks lifts through Sylow restriction. -/
theorem coprime_prime_power_total_comparison_four_of_two_dimensional_blocks
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hm : orderOf (p : ZMod q) = 2) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let P : Sylow q G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_four_of_two_dimensional_blocks P.isPGroup' hc Y ρ L hL hy hd hm
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- In the second active range with block dimension at least three,
zero, one and two moving blocks
all fit in the coefficient subspace count. -/
theorem split_projection_fiber_card_le_below_third_active_dimension {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 3 * orderOf (p : ZMod q))
    (hm : 3 ≤ orderOf (p : ZMod q) ∨
      (orderOf (p : ZMod q) = 2 ∧ (Module.finrank (ZMod p) (V ⧸ L) = 5 ∨ p = 2)))
    (hd₂ : 2 * orderOf (p : ZMod q) ≤ Module.finrank (ZMod p) (V ⧸ L)) (J : Subgroup G) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let m := orderOf (p : ZMod q)
  have hm₂ : 2 ≤ m := by
    rcases hm with h | h <;> change _ ≤ orderOf (p : ZMod q) <;> omega
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  obtain ⟨k, hk⟩ := order_dvd_finrank_averaging_kernel (hG.to_subgroup J) τ hr
  change Module.finrank F W = m * k at hk
  have hw := (Submodule.finrank_le (R := F) W).trans
    (finrank_quotient_le_of_le (le_invariantSpan (ρ.comp J.subtype) L))
  have hk₂ : k ≤ 2 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left m (show 3 ≤ k by omega)
    rw [← hk, Nat.mul_comm m 3] at hh
    exact (not_le_of_gt hd) (hh.trans hw)
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with h | h | h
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
    refine split_one_block_projection_coordinate_sum_le_of_capacity hG hc Y ρ L J (by omega) hW ?_
    have he : Module.finrank F (Fin m → F) = m := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rcases hm with hm | ⟨hm', hd'⟩
    · by_cases hm₄ : 4 ≤ m
      · left
        have he₄ : 4 ≤ Module.finrank F (Fin m → F) := by rwa [he]
        have hh := prime_pow_finrank_add_one_le_card_submodules he₄
        rwa [he] at hh
      · have h₃ : m = 3 := by
          change 3 ≤ m at hm
          omega
        have hp : p.Prime := Fact.out
        have hfour : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
        by_cases hp₅ : 5 ≤ p
        · right
          right
          change 2 * m ≤ Module.finrank F (V ⧸ L) at hd₂
          change Module.finrank F (V ⧸ L) < 3 * m at hd
          have h₆ : 6 ≤ Module.finrank F (V ⧸ L) := by omega
          have h₉ : Module.finrank F (V ⧸ L) < 9 := by omega
          exact Or.inl ⟨h₃, h₆, h₉, hp₅⟩
        · left
          have hps : p = 2 ∨ p = 3 := by have := hp.two_le; omega
          have h := twice_projective_plane_add_two_le_card_submodules_finrank_three (V := Fin m → F)
            (he.trans h₃)
          have hh : p ^ m + 1 ≤ 2 * (p ^ 2 + p + 1) + 2 := by
            rcases hps with h | h <;> rw [h, h₃] <;> decide
          exact hh.trans h
    · have hm' : m = 2 := hm'
      by_cases hp : p = 2
      · left
        have hcap := prime_add_three_le_card_submodules_finrank_two (V := Fin m → F) (he.trans hm')
        have hpow : p ^ m + 1 ≤ p + 3 := by rw [hm', hp]; decide
        exact hpow.trans hcap
      · have hp₃ : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hm', hd'.resolve_right hp, hp₃⟩)))
  · have hW : Module.finrank F W = 2 * m := by rw [hk, h, Nat.mul_comm]
    rcases hm with hm | ⟨hm', hd'⟩
    · exact split_projection_coordinate_sum_le_submodules_of_two_moving_blocks hG hc Y ρ L J hm hW
    · let A := linear_fixed_submodule ⊤ τ
      let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
      have hcompl := isCompl_fixed_averaging_kernel (⊤ : Subgroup J) τ hr
      have ha := Submodule.finrank_add_eq_of_isCompl hcompl
      change Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) at ha
      have hm' : m = 2 := hm'
      rw [hW, hm'] at ha
      have hb := ha.trans_le (finrank_quotient_le_of_le (le_invariantSpan (ρ.comp J.subtype) L))
      refine (split_projection_coordinate_sum_le_of_two_moving_blocks hG hc Y ρ L J (by omega) hW).trans ?_
      change Nat.card (Submodule F A) * (p ^ (2 * m) + 1 + (p ^ m + 1) * p ^ m) ≤ _
      rw [hm']
      rcases hd' with hdf | hp
      · change Module.finrank F (V ⧸ L) = 5 at hdf
        have ha₁ : Module.finrank F A ≤ 1 := by omega
        exact card_submodule_mul_two_block_weight_le_of_five hdf ha₁
      · subst p
        have hWV : Module.finrank (ZMod 2) W = 4 := by rw [hW, hm']
        have hcap := char_two_two_block_weight_le_card_submodules hWV
        refine (card_submodule_mul_le_of_isCompl_of_bound hcompl hcap).trans ?_
        let f := L.mapQ M LinearMap.id (le_invariantSpan (ρ.comp J.subtype) L)
        have hf : Function.Surjective f := by
          intro x
          obtain ⟨v, rfl⟩ := M.mkQ_surjective x
          exact ⟨L.mkQ v, rfl⟩
        exact Nat.card_le_card_of_injective (Submodule.comap f) (Submodule.comap_injective_of_surjective hf)

/-- Below the third active dimension, the exact-order comparison holds
for larger blocks and for two-dimensional blocks with sufficient capacity. -/
theorem coprime_prime_power_total_comparison_below_third_active_dimension_of_capacity {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) < 3 * orderOf (p : ZMod q))
    (hm :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      3 ≤ orderOf (p : ZMod q) ∨
        (orderOf (p : ZMod q) = 2 ∧ (Module.finrank (ZMod p) (V ⧸ L) = 5 ∨ p = 2))) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let P : Sylow q G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  change Module.finrank (ZMod p) (V ⧸ L) < _ at hd
  by_cases hlt : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q)
  · exact coprime_prime_power_total_comparison_below_twice_first_active_dimension S B hi hc hlt
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨hcard, hcount⟩ := split_prime_power_total_comparison_of_projection_bounds
    Y ρ L hL hy
    (split_projection_fiber_card_le_below_third_active_dimension P.isPGroup' hc Y ρ L hL hy hd hm (le_of_not_gt hlt))
  exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance,
    hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

theorem coprime_prime_power_total_comparison_below_third_active_dimension {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) < 3 * orderOf (p : ZMod q))
    (hm : 2 ≤ orderOf (p : ZMod q)) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  by_cases h₃ : 3 ≤ orderOf (p : ZMod q)
  · exact coprime_prime_power_total_comparison_below_third_active_dimension_of_capacity S B hi hc hd
      (Or.inl h₃)
  have h₂ : orderOf (p : ZMod q) = 2 := by omega
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let d := Module.finrank (ZMod p) (V ⧸ L)
  change d < 3 * orderOf (p : ZMod q) at hd
  by_cases hlow : d < 2 * orderOf (p : ZMod q)
  · exact coprime_prime_power_total_comparison_below_twice_first_active_dimension S B hi hc hlow
  have hd' : d = 4 ∨ d = 5 := by omega
  rcases hd' with hdf | hdf
  · exact coprime_prime_power_total_comparison_four_of_two_dimensional_blocks S B hi hc hdf h₂
  · exact coprime_prime_power_total_comparison_below_third_active_dimension_of_capacity S B hi hc hd
      (Or.inr ⟨h₂, Or.inl hdf⟩)

open Classical in
/-- Each scalar coordinate is fixed on the whole line when its character
is trivial on the projection, and has only zero fixed otherwise. -/
theorem mem_scalar_fixed_line_iff {G F : Type*} [Group G] [Field F]
    (χ : G →* Fˣ) (J : Subgroup G) (x : F) :
    x ∈ (if χ.comp J.subtype = 1 then ⊤ else ⊥ : Submodule F F) ↔
      ∀ g ∈ J, (χ g : F) * x = x := by
  classical
  by_cases h : χ.comp J.subtype = 1
  · rw [if_pos h]
    refine ⟨fun _ g hg => ?_, fun _ => Submodule.mem_top⟩
    have hh : χ g = 1 := DFunLike.congr_fun h (⟨g, hg⟩ : J)
    rw [hh, Units.val_one, one_mul]
  · rw [if_neg h, Submodule.mem_bot]
    refine ⟨fun hx g _ => by rw [hx, mul_zero], fun hx => ?_⟩
    by_contra hn
    apply h
    apply MonoidHom.ext
    intro g
    apply Units.ext
    exact mul_right_cancel₀ hn ((hx g.val g.property).trans (one_mul x).symm)

open Classical in
/-- In a diagonal plane action the fixed space is the product of the
fixed parts of the two scalar lines. -/
theorem map_fixed_submodule_eq_prod_of_scalar_characters {G V F : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) (J : Subgroup G)
    (e : V ≃ₗ[F] (F × F)) (χ₁ χ₂ : G →* Fˣ)
    (he : ∀ g v, e (ρ g v) = ((χ₁ g : F) * (e v).1, (χ₂ g : F) * (e v).2)) :
    (linear_fixed_submodule J ρ).map e.toLinearMap =
      (if χ₁.comp J.subtype = 1 then ⊤ else ⊥ : Submodule F F).prod
        (if χ₂.comp J.subtype = 1 then ⊤ else ⊥ : Submodule F F) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(mem_scalar_fixed_line_iff χ₁ J _).mpr (fun g hg => by
      have hh := he g v
      rw [hv g hg] at hh
      exact (congrArg Prod.fst hh).symm),
      (mem_scalar_fixed_line_iff χ₂ J _).mpr (fun g hg => by
        have hh := he g v
        rw [hv g hg] at hh
        exact (congrArg Prod.snd hh).symm)⟩
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    intro g hg
    apply e.injective
    rw [he, e.apply_symm_apply]
    exact Prod.ext ((mem_scalar_fixed_line_iff χ₁ J _).mp hx.1 g hg)
      ((mem_scalar_fixed_line_iff χ₂ J _).mp hx.2 g hg)


/-- For invariant bottom intersection, equality of the bottom and
projection fixed spaces descends to unit section multiplicity. -/
theorem splitCoordinateMultiplicity_eq_one_of_equal_fixed_submodules {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    [Module (ZMod p) V] (hG : IsPGroup q G) (hc : p.Coprime q)
    (Y : Subgroup G) (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (z : SplitIntervalCoordinates Y ρ L)
    (hfixed : linear_fixed_submodule Y (quotientModuleAction ρ L hL) =
      linear_fixed_submodule z.val.1 (quotientModuleAction ρ L hL)) :
    splitCoordinateMultiplicity Y ρ L z = 1 := by
  let F := ZMod p
  let J := z.val.1
  let D := z.val.2
  let β := quotientModuleAction ρ L hL
  let τ := quotientModuleAction (ρ.comp J.subtype) D (fun g => z.property.2.2 g.val g.property)
  let A := linear_fixed_submodule (Y.subgroupOf J) τ
  let B := linear_fixed_submodule ⊤ τ
  let f := L.mapQ D LinearMap.id z.property.2.1
  let : Fintype Y := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc Y
  have he (g : J) (v : V ⧸ L) : f (β g.val v) = τ g (f v) := by
    obtain ⟨x, rfl⟩ := L.mkQ_surjective v
    rfl
  have hAB : A = B := by
    apply le_antisymm _ (fun v hv g _ => hv g (Subgroup.mem_top g))
    intro x hx g _
    have hs : Function.Surjective f := by
      intro w
      obtain ⟨v, rfl⟩ := D.mkQ_surjective w
      exact ⟨L.mkQ v, rfl⟩
    obtain ⟨v, rfl⟩ := hs x
    have hh (y : Y) : β y.val v - v ∈ f.ker := by
      change f (β y.val v - v) = 0
      rw [map_sub, he ⟨y.val, z.property.1 y.property⟩,
        hx ⟨y.val, z.property.1 y.property⟩ y.property, sub_self]
    obtain ⟨w, hw, hwv⟩ := exists_fixed_representative_of_fixed_quotient Y β hr f.ker v hh
    have hy : w ∈ linear_fixed_submodule Y β := fun y hy => hw ⟨y, hy⟩
    rw [hfixed] at hy
    have hfw : f w = f v := by
      change f (w - v) = 0 at hwv
      rw [map_sub] at hwv
      exact sub_eq_zero.mp hwv
    change τ g (f v) = f v
    rw [← hfw, ← he, hy g.val g.property]
  change Nat.card (A ⧸ B.comap A.subtype) = 1
  rw [← hAB, Submodule.comap_subtype_self, Nat.card_unique]


open Classical in
/-- A comparison can bound two marked contributions by the larger of
their cardinalities when the weights sum to the model's single supplement. -/
theorem sum_two_mark_weights_le_max {I : Type*} [Fintype I] (P₁ P₂ : I → Prop)
    (n s C : ℕ) (hs : s ≤ n) :
    (∑ J : I, (C + (if P₁ J then n - s else 0) + (if P₂ J then s else 0))) ≤
      C * Nat.card I + n * max (Nat.card {J : I // P₁ J}) (Nat.card {J : I // P₂ J}) := by
  classical
  let : Fintype {J : I // P₁ J} := Fintype.ofFinite _
  let : Fintype {J : I // P₂ J} := Fintype.ofFinite _
  let M := max (Nat.card {J : I // P₁ J}) (Nat.card {J : I // P₂ J})
  have hc (P : I → Prop) (r : ℕ) : (∑ J : I, if P J then r else 0) = r * Nat.card {J : I // P J} := by
    let : Fintype {J : I // P J} := Fintype.ofFinite _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hI : Fintype.card {J : I // P J} = (Finset.univ.filter (fun j : I => P j)).card :=
      Fintype.card_subtype _
    simp only [Finset.sum_const, nsmul_eq_mul, ← hI, Nat.card_eq_fintype_card, Nat.cast_id, Nat.mul_comm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hc, hc]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_id]
  have hw : (n - s) * Nat.card {J : I // P₁ J} + s * Nat.card {J : I // P₂ J} ≤ n * M := by
    calc
      _ ≤ (n - s) * M + s * M :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _)) (Nat.mul_le_mul_left _ (le_max_right _ _))
      _ = _ := by rw [← Nat.add_mul, Nat.sub_add_cancel hs]
  rw [Nat.mul_comm (Nat.card I) C, Nat.add_assoc]
  exact Nat.add_le_add_left hw _


/-- If the invariant coefficient quotient has no bottom-fixed vectors, the
bottom and every projection have the same fixed space. The direct product
therefore bounds the interval at its exact index. -/
theorem split_prime_power_total_comparison_of_invariant_fixed_eq_bot {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hY : linear_fixed_submodule Y (quotientModuleAction ρ L hL) = ⊥) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  apply split_prime_power_total_comparison_of_projection_bounds Y ρ L (fun g _ => hL g) hi
  intro J
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
  apply split_projection_coordinate_sum_le_of_unit_multiplicity Y ρ L J
  intro z
  apply splitCoordinateMultiplicity_eq_one_of_equal_fixed_submodules hG hc Y ρ L hL z.val
  rw [hY]
  symm
  apply bot_unique
  rw [← hY]
  intro v hv g hg
  exact hv g (z.val.property.1 hg)

/-- In an invariant diagonal plane, two characters nontrivial on the bottom
projection leave no bottom-fixed vectors. -/
theorem split_prime_power_total_comparison_of_two_bottom_active_characters {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (ZMod p × ZMod p)) (χ₁ χ₂ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) =
      ((χ₁ g : ZMod p) * (e v).1, (χ₂ g : ZMod p) * (e v).2))
    (h₁ : χ₁.comp Y.subtype ≠ 1) (h₂ : χ₂.comp Y.subtype ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  apply split_prime_power_total_comparison_of_invariant_fixed_eq_bot hG hc Y ρ L hL hi
  apply Submodule.map_injective_of_injective e.injective
  rw [map_fixed_submodule_eq_prod_of_scalar_characters _ Y e χ₁ χ₂ he,
    if_neg h₁, if_neg h₂, Submodule.map_bot, Submodule.prod_bot]

/-- A one-dimensional fixed part in an invariant plane leaves exactly one
moving line, whose projection fiber has at most twice the line weight. -/
theorem split_projection_fiber_bound_of_invariant_fixed_line {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod q) = 1)
    (J : Subgroup G)
    (hf : Module.finrank (ZMod p) (linear_fixed_submodule J (quotientModuleAction ρ L hL)) = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤ 2 * (p + 1) := by
  let F := ZMod p
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  let A := linear_fixed_submodule (⊤ : Subgroup J) τ
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  have he : M = L :=
    le_antisymm (invariantSpan_le σ le_rfl (fun g => hL g.val)) (le_invariantSpan σ L)
  have hM : Module.finrank F (V ⧸ M) = 2 := by rw [he]; exact hd
  have hA : Module.finrank F A = 1 := (finrank_fixed_saturated_eq_of_invariant ρ L hL J).trans hf
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hAW : Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) :=
    Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
  have hW : Module.finrank F W = orderOf (p : ZMod q) := by rw [hm]; omega
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
  refine (split_one_block_projection_coordinate_sum_le hG hc Y ρ L J (by omega) hW).trans ?_
  change Nat.card (Submodule F A) * (p ^ orderOf (p : ZMod q) + 1) ≤ _
  rw [hm, pow_one]
  exact Nat.mul_le_mul_right _ (card_submodule_le_two_of_finrank_le_one hA.le)

set_option maxHeartbeats 1300000 in
/-- Each singly moving projection costs at most the single-line supplement.
Splitting the full supplement between the two characters bounds the total
by the larger of the two detected projection counts. -/
theorem split_interval_card_le_of_two_scalar_marks {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod q) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (ZMod p × ZMod p)) (χ₁ χ₂ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) =
      ((χ₁ g : ZMod p) * (e v).1, (χ₂ g : ZMod p) * (e v).2)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let I := {J : Subgroup G // Y ≤ J}
    let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
    let R := p ^ 2 + 1 + (p + 1) * p
    Nat.card {K : Subgroup E // B ≤ K} ≤ C * Nat.card I + (R - C) *
      max (Nat.card {J : I // χ₁.comp J.val.subtype ≠ 1})
        (Nat.card {J : I // χ₂.comp J.val.subtype ≠ 1}) := by
  classical
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let Z := {K : Subgroup E // B ≤ K}
  let I := {J : Subgroup G // Y ≤ J}
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let C := Nat.card (Submodule F Q)
  let R := p ^ 2 + 1 + (p + 1) * p
  let n := R - C
  let s := 2 * (p + 1) - C
  let P₁ (J : I) := χ₁.comp J.val.subtype ≠ 1
  let P₂ (J : I) := χ₂.comp J.val.subtype ≠ 1
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype I := Fintype.ofFinite _
  have hs₀ : p + 3 ≤ C := prime_add_three_le_card_submodules_finrank_two hd
  have hp := (Fact.out : p.Prime).two_le
  have hpoly : 2 * (p + 1) ≤ R ∧ 4 * (p + 1) ≤ R + (p + 3) := by
    dsimp [R]
    constructor <;> nlinarith [Nat.mul_le_mul_right p hp]
  have hsn : 2 * s ≤ n := by dsimp [s, n]; omega
  let f (K : Z) : I := ⟨K.val.map SemidirectProduct.rightHom,
    (splitIntervalCoordinates Y ρ L (fun g _ => hL g) K).property.1⟩
  have hsJ (J : Subgroup G) : J ≤ linearSubspaceStabilizer ρ L :=
    fun g _ => ⟨hL g, hL g⁻¹⟩
  have hl : (⊤ : Submodule (ZMod p) (ZMod p)).prod
      (⊥ : Submodule (ZMod p) (ZMod p)) = (LinearMap.snd F F F).ker := by
    ext x
    simp only [Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and,
      LinearMap.mem_ker, LinearMap.snd_apply]
  have hr : (⊥ : Submodule (ZMod p) (ZMod p)).prod
      (⊤ : Submodule (ZMod p) (ZMod p)) = (LinearMap.fst F F F).ker := by
    ext x
    simp only [Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, and_true,
      LinearMap.mem_ker, LinearMap.fst_apply]
  have hbound (J : I) : Nat.card {K : Z // K.val.map SemidirectProduct.rightHom = J.val} ≤
      C + (if P₁ J then n - s else 0) + (if P₂ J then s else 0) := by
    by_cases h₁ : χ₁.comp J.val.subtype = 1 <;> by_cases h₂ : χ₂.comp J.val.subtype = 1
    · rw [if_neg (not_not.mpr h₁), if_neg (not_not.mpr h₂), add_zero, add_zero]
      let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J.val} := Fintype.ofFinite _
      rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J.val]
      apply split_projection_coordinate_sum_le_of_unit_multiplicity Y ρ L J.val
      intro z
      apply splitCoordinateMultiplicity_eq_one_of_equal_fixed_submodules hG hc Y ρ L hL z.val
      rw [z.property]
      suffices htop : linear_fixed_submodule J.val β = ⊤ by
        rw [htop]
        apply top_unique
        intro v hv g hg
        have hfix : v ∈ linear_fixed_submodule J.val β := htop.symm ▸ hv
        exact hfix g (J.property hg)
      apply top_unique
      intro v _ g hg
      apply e.injective
      rw [he, show χ₁ g = 1 from DFunLike.congr_fun h₁ (⟨g, hg⟩ : J.val),
        show χ₂ g = 1 from DFunLike.congr_fun h₂ (⟨g, hg⟩ : J.val)]
      simp
    · have hJ : Module.finrank F (linear_fixed_submodule J.val β) = 1 := by
        rw [← LinearEquiv.finrank_map_eq e, map_fixed_submodule_eq_prod_of_scalar_characters β _ e χ₁ χ₂ he,
          if_pos h₁, if_neg h₂, hl,
          LinearMap.ker_snd, LinearMap.finrank_range_of_inj (f := LinearMap.inl F F F) LinearMap.inl_injective, Module.finrank_self]
      have h := split_projection_fiber_bound_of_invariant_fixed_line hG hc Y ρ L hL hi hd hm J.val hJ
      rw [if_neg (not_not.mpr h₁), if_pos h₂, add_zero]
      exact h.trans (show 2 * (p + 1) ≤ C + s by dsimp [s]; omega)
    · have hJ : Module.finrank F (linear_fixed_submodule J.val β) = 1 := by
        rw [← LinearEquiv.finrank_map_eq e, map_fixed_submodule_eq_prod_of_scalar_characters β _ e χ₁ χ₂ he,
          if_neg h₁, if_pos h₂, hr,
          LinearMap.ker_fst, LinearMap.finrank_range_of_inj (f := LinearMap.inr F F F) LinearMap.inr_injective, Module.finrank_self]
      have h := split_projection_fiber_bound_of_invariant_fixed_line hG hc Y ρ L hL hi hd hm J.val hJ
      rw [if_pos h₁, if_neg (not_not.mpr h₂), add_zero]
      exact h.trans (show 2 * (p + 1) ≤ C + (n - s) by dsimp [s] at *; omega)
    · rw [if_pos h₁, if_pos h₂]
      have h := split_projection_fiber_bound_of_one_dimensional_blocks_in_two
        hG hc Y ρ L (fun g _ => hL g) hi hd hm J.val
      dsimp only at h
      rw [if_pos (hsJ J.val)] at h
      exact h.trans (show max C R ≤ C + (n - s) + s by dsimp [n] at *; omega)
  change Nat.card Z ≤ _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  refine le_trans (Finset.sum_le_sum (fun J _ => ?_)) (sum_two_mark_weights_le_max P₁ P₂ n s C (by omega))
  let t : {K // f K = J} ≃ {K : Z // K.val.map SemidirectProduct.rightHom = J.val} :=
    Equiv.subtypeEquivRight (fun K => ⟨fun h => congrArg Subtype.val h,
      fun h => Subtype.ext (show (f K).val = J.val from h)⟩)
  rw [Nat.card_congr t]
  convert! hbound J using 1
  by_cases h₁ : P₁ J <;> by_cases h₂ : P₂ J <;> simp [h₁, h₂]

/-- A single prime-field scalar character trivial on the bottom projection
realizes the marked upper bound, including when the supplement vanishes. -/
theorem split_prime_power_total_comparison_two_of_scalar_mark {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (ZMod p × ZMod p)) (hm : orderOf (p : ZMod q) = 1)
    (χ : G →* (ZMod p)ˣ) (hY : χ.comp Y.subtype = 1)
    (hsource : let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      let I := {J : Subgroup G // Y ≤ J}
      let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
      let R := p ^ 2 + 1 + (p + 1) * p
      Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card I + (R - C) *
        Nat.card {J : I // χ.comp J.val.subtype ≠ 1}) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let Q := V ⧸ L
  let I := {J : Subgroup G // Y ≤ J}
  let C := Nat.card (Submodule F Q)
  let R := p ^ 2 + 1 + (p + 1) * p
  let D := Multiplicative Q × Multiplicative (Fin a → ZMod q)
  let P (J : I) := χ.comp J.val.subtype ≠ 1
  change Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card I + (R - C) *
    Nat.card {J : I // P J} at hsource
  have hcentral (hh : (R - C) * Nat.card {J : I // P J} = 0) :
      Nat.card D = B.index ∧ Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
    apply split_prime_power_total_comparison_of_count_bound Y ρ L hL hi
    rw [hh, add_zero, Nat.mul_comm] at hsource
    exact hsource
  by_cases hsize : C ≤ R
  swap
  · exact ⟨D, inferInstance, hcentral (by rw [Nat.sub_eq_zero_of_le (le_of_not_ge hsize), zero_mul])⟩
  by_cases hχ : χ = 1
  · have : IsEmpty {J : I // P J} := ⟨fun J => J.property (by simp [P, hχ])⟩
    exact ⟨D, inferInstance, hcentral (by rw [Nat.card_of_isEmpty, mul_zero])⟩
  let χr := χ.rangeRestrict
  let : Nontrivial χ.range := by
    by_contra! h
    apply hχ
    apply MonoidHom.ext
    intro g
    exact congrArg Subtype.val (Subsingleton.elim (χr g) 1)
  have hker (J : Subgroup G) : J ≤ χr.ker ↔ χ.comp J.subtype = 1 := by
    constructor
    · intro h
      apply MonoidHom.ext
      intro g
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp (h g.property))
    · intro h g hg
      exact MonoidHom.mem_ker.mpr (Subtype.ext (DFunLike.congr_fun h (⟨g, hg⟩ : J)))
  have hmarks : Nat.card {J : I // P J} = Nat.card {J : I // ¬ J.val ≤ χr.ker} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun J => not_congr (hker J.val).symm))
  rw [hmarks] at hsource
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  refine split_prime_power_total_comparison_of_scalar_plane_and_marked_character hG hc Y ρ L hL hi
    e (Module.finrank_self F) ψ hψ χr χ.rangeRestrict_surjective ((hker Y).mpr hY) ?_ ?_
  · simpa only [Nat.mul_one, pow_one] using hsize
  · simpa only [Nat.mul_one, pow_one] using hsource

/-- In an invariant plane with two prime-field coordinates and trivial bottom
action, the more frequently active scalar character realizes the total bound. -/
theorem split_prime_power_total_comparison_two_of_diagonal_trivial_bottom {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod q) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (ZMod p × ZMod p)) (χ₁ χ₂ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) =
      ((χ₁ g : ZMod p) * (e v).1, (χ₂ g : ZMod p) * (e v).2))
    (h₁ : χ₁.comp Y.subtype = 1) (h₂ : χ₂.comp Y.subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  let I := {J : Subgroup G // Y ≤ J}
  let A₁ := Nat.card {J : I // χ₁.comp J.val.subtype ≠ 1}
  let A₂ := Nat.card {J : I // χ₂.comp J.val.subtype ≠ 1}
  have hb := split_interval_card_le_of_two_scalar_marks hG hc Y ρ L hL hi hd hm e χ₁ χ₂ he
  change Nat.card _ ≤ _ + _ * max A₁ A₂ at hb
  by_cases h : A₁ ≤ A₂
  · apply split_prime_power_total_comparison_two_of_scalar_mark hG hc Y ρ L (fun g _ => hL g)
      hi e hm χ₂ h₂
    rw [max_eq_right h] at hb
    exact hb
  · apply split_prime_power_total_comparison_two_of_scalar_mark hG hc Y ρ L (fun g _ => hL g)
      hi e hm χ₁ h₁
    rw [max_eq_left (le_of_not_ge h)] at hb
    exact hb

/-- If the bottom acts nontrivially on the first line, only changes in the
second line can increase the section multiplicity. -/
theorem split_prime_power_total_comparison_two_of_one_bottom_active_character {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod q) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (ZMod p × ZMod p)) (χ₁ χ₂ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) =
      ((χ₁ g : ZMod p) * (e v).1, (χ₂ g : ZMod p) * (e v).2))
    (h₁ : χ₁.comp Y.subtype ≠ 1) (h₂ : χ₂.comp Y.subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let C := Nat.card (Submodule F (V ⧸ L))
  let R := p ^ 2 + 1 + (p + 1) * p
  let P (J : Subgroup G) := χ₂.comp J.subtype ≠ 1
  apply split_prime_power_total_comparison_two_of_scalar_mark hG hc Y ρ L
    (fun g _ => hL g) hi e hm χ₂ h₂
  apply split_interval_card_le_of_marked_projection_bounds Y ρ L (fun g _ => hL g) P C (R - C)
  intro J
  dsimp only
  by_cases hJ : χ₂.comp J.subtype = 1
  · rw [if_neg (not_not.mpr hJ), add_zero]
    let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
    rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
    apply split_projection_coordinate_sum_le_of_unit_multiplicity Y ρ L J
    intro z
    apply splitCoordinateMultiplicity_eq_one_of_equal_fixed_submodules hG hc Y ρ L hL z.val
    rw [z.property]
    have hJ₁ : χ₁.comp J.subtype ≠ 1 := by
      intro h
      apply h₁
      apply MonoidHom.ext
      intro g
      exact DFunLike.congr_fun h (⟨g.val, z.property ▸ z.val.property.1 g.property⟩ : J)
    apply Submodule.map_injective_of_injective e.injective
    rw [map_fixed_submodule_eq_prod_of_scalar_characters _ Y e χ₁ χ₂ he,
      map_fixed_submodule_eq_prod_of_scalar_characters _ J e χ₁ χ₂ he,
      if_neg h₁, if_pos h₂, if_neg hJ₁, if_pos hJ]
  · rw [if_pos hJ]
    have hb := split_projection_fiber_bound_of_one_dimensional_blocks_in_two
      hG hc Y ρ L (fun g _ => hL g) hi hd hm J
    dsimp only at hb
    rw [if_pos (show J ≤ linearSubspaceStabilizer ρ L from fun g _ => ⟨hL g, hL g⁻¹⟩)] at hb
    exact hb.trans (show max C R ≤ C + (R - C) by omega)

/-- An invariant plane that splits into two scalar lines admits an
exact-index total comparison for every bottom action. -/
theorem split_prime_power_total_comparison_two_of_invariant_diagonal {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod q) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (ZMod p × ZMod p)) (χ₁ χ₂ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) =
      ((χ₁ g : ZMod p) * (e v).1, (χ₂ g : ZMod p) * (e v).2)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let β := quotientModuleAction ρ L hL
  by_cases h₁ : χ₁.comp Y.subtype = 1 <;> by_cases h₂ : χ₂.comp Y.subtype = 1
  · exact split_prime_power_total_comparison_two_of_diagonal_trivial_bottom
      hG hc Y ρ L hL hi hd hm e χ₁ χ₂ he h₁ h₂
  · let e' := e.trans (LinearEquiv.prodComm F F F)
    have he' (g : G) (v : Q) : e' (β g v) = ((χ₂ g : F) * (e' v).1, (χ₁ g : F) * (e' v).2) := by
      change Prod.swap (e (β g v)) = _
      rw [he]
      rfl
    exact split_prime_power_total_comparison_two_of_one_bottom_active_character
      hG hc Y ρ L hL hi hd hm e' χ₂ χ₁ he' h₂ h₁
  · exact split_prime_power_total_comparison_two_of_one_bottom_active_character
      hG hc Y ρ L hL hi hd hm e χ₁ χ₂ he h₁ h₂
  · obtain ⟨hcard, hcount⟩ := split_prime_power_total_comparison_of_two_bottom_active_characters
      hG hc Y ρ L hL hi e χ₁ χ₂ he h₁ h₂
    exact ⟨Multiplicative Q × Multiplicative (Fin a → ZMod q), inferInstance, hcard, hcount⟩

/-- For odd projected prime, every invariant plane with first active
dimension one admits an exact-index total comparison. -/
theorem split_prime_power_total_comparison_two_of_invariant_odd {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod q) = 1) (hq₂ : q ≠ 2) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let β := quotientModuleAction ρ L hL
  obtain ⟨e, χ₁, χ₂, he⟩ := exists_two_scalar_characters_of_two_dimensional_action_odd hG hc hd hm hq₂ β
  exact split_prime_power_total_comparison_two_of_invariant_diagonal hG hc Y ρ L hL hi hd hm e χ₁ χ₂ he

/-- The odd projected-prime comparison in relative dimension two lifts
through Sylow restriction. -/
theorem coprime_prime_power_total_comparison_two_of_one_dimensional_blocks_odd
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 2)
    (hm : orderOf (p : ZMod q) = 1) (hq₂ : q ≠ 2) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let P : Sylow q G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  by_cases hst : linearSubspaceStabilizer ρ L = ⊤
  swap
  · exact coprime_prime_power_total_comparison_two_of_one_dimensional_blocks_of_proper_stabilizer
      S B hi hc hd hm P hst
  have hLg (g : P) : ∀ v ∈ L, ρ g v ∈ L :=
    (show g ∈ linearSubspaceStabilizer ρ L from hst.symm ▸ Subgroup.mem_top g).1
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_two_of_invariant_odd P.isPGroup' hc Y ρ L hLg hy hd hm hq₂
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- If a projection acts irreducibly on the coefficient quotient, its kernel
intersection is either the bottom intersection or the full coefficient space. -/
theorem split_projection_fiber_bound_of_irreducible_quotient {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (J : Subgroup G)
    (hJ : ∀ U : Submodule (ZMod p) (V ⧸ L),
      (∀ j ∈ J, ∀ v ∈ U, quotientModuleAction ρ L hL j v ∈ U) → U = ⊥ ∨ U = ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (linear_fixed_submodule Y (quotientModuleAction ρ L hL)) + 1 := by
  classical
  let F := ZMod p
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Fintype T := Fintype.ofFinite _
  let M := Nat.card (linear_fixed_submodule Y (quotientModuleAction ρ L hL))
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
  change (∑ z : T, splitCoordinateMultiplicity Y ρ L z.val) ≤ M + 1
  have hd (z : T) : z.val.val.2 = L ∨ z.val.val.2 = ⊤ := by
    let D := z.val.val.2
    have hcD : (D.map L.mkQ).comap L.mkQ = D := by
      rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr z.val.property.2.1]
    have hst (j : G) (hj : j ∈ J) (v : V ⧸ L) (hv : v ∈ D.map L.mkQ) :
        quotientModuleAction ρ L hL j v ∈ D.map L.mkQ := by
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
      rw [quotientModuleAction_mkQ]
      exact Submodule.mem_map.mpr ⟨ρ j x, z.val.property.2.2 j (z.property.symm ▸ hj) x hx, rfl⟩
    rcases hJ (D.map L.mkQ) hst with h | h
    · left
      rwa [h, Submodule.comap_bot, Submodule.ker_mkQ, eq_comm] at hcD
    · right
      rwa [h, Submodule.comap_top, eq_comm] at hcD
  let b (z : T) : Bool := decide (z.val.val.2 = L)
  have hb : Function.Injective b := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext (x.property.trans y.property.symm)
    have hxy : x.val.val.2 = L ↔ y.val.val.2 = L :=
      decide_eq_decide.mp he
    by_cases hx : x.val.val.2 = L
    · exact hx.trans (hxy.mp hx).symm
    · exact ((hd x).resolve_left hx).trans ((hd y).resolve_left (fun hy => hx (hxy.mpr hy))).symm
  let w (a : Bool) : ℕ := if a then M else 1
  have hw (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ w (b z) := by
    by_cases h : z.val.val.2 = L
    · simpa only [w, b, h, decide_true, if_pos rfl] using
        splitCoordinateMultiplicity_le_card_bottom_fixed_of_invariant Y ρ L hL z.val h
    · have htop := (hd z).resolve_left h
      have hact : quotientModuleAction (ρ.comp z.val.val.1.subtype) z.val.val.2
          (fun g => z.val.property.2.2 g.val g.property) = 1 := by
        have : Subsingleton (V ⧸ z.val.val.2) :=
          htop.symm ▸ (inferInstance : Subsingleton (V ⧸ (⊤ : Submodule F V)))
        ext g v
        exact Subsingleton.elim _ _
      simpa only [w, b, h, decide_false, Bool.false_eq_true, if_false] using
        (splitCoordinateMultiplicity_eq_one_of_quotient_action_eq_one Y ρ L z.val hact).le
  calc
    _ ≤ ∑ z : T, w (b z) := Finset.sum_le_sum (fun z _ => hw z)
    _ = ∑ z ∈ Finset.univ.image b, w z := by rw [Finset.sum_image hb.injOn]
    _ ≤ ∑ z : Bool, w z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by simp [w]

/-- A nontrivial projected bottom action on a plane fixes at most one
dimension. Irreducible projections therefore fit the central weight. -/
theorem split_projection_fiber_bound_of_irreducible_plane_active_bottom {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype ≠ 1) (J : Subgroup G)
    (hJ : ∀ U : Submodule (ZMod p) (V ⧸ L),
      (∀ j ∈ J, ∀ v ∈ U, quotientModuleAction ρ L hL j v ∈ U) → U = ⊥ ∨ U = ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let Q := V ⧸ L
  let A := linear_fixed_submodule Y (quotientModuleAction ρ L hL)
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype A := Fintype.ofFinite _
  have hA : A ≠ ⊤ := by
    intro ht
    apply hY
    ext g v
    exact (show v ∈ A from ht.symm ▸ Submodule.mem_top) g.val g.property
  have hr : Module.finrank F A < Module.finrank F (⊤ : Submodule F Q) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_top hA)
  rw [finrank_top, hd] at hr
  have hcard : Nat.card A ≤ p := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    exact (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show Module.finrank F A ≤ 1 by omega)).trans_eq (pow_one p)
  exact (split_projection_fiber_bound_of_irreducible_quotient hc Y ρ L hL hi J hJ).trans
    ((Nat.add_le_add_right hcard 1).trans ((by omega : p + 1 ≤ p + 3).trans
      (prime_add_three_le_card_submodules_finrank_two hd)))

/-- In an irreducible coefficient action, an invariant bottom-fixed
space is either the whole space or zero. The active case is central. -/
theorem split_prime_power_total_comparison_of_irreducible_and_invariant_bottom_fixed {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype ≠ 1)
    (hirr : ∀ U : Submodule (ZMod p) (V ⧸ L),
      (∀ g, ∀ v ∈ U, quotientModuleAction ρ L hL g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hfix : ∀ g, ∀ v ∈ linear_fixed_submodule Y (quotientModuleAction ρ L hL),
      quotientModuleAction ρ L hL g v ∈ linear_fixed_submodule Y (quotientModuleAction ρ L hL)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  apply split_prime_power_total_comparison_of_invariant_fixed_eq_bot hG hc Y ρ L hL hi
  refine (hirr _ hfix).resolve_right (fun ht => hY ?_)
  ext g v
  exact (show v ∈ linear_fixed_submodule Y (quotientModuleAction ρ L hL) from
    ht.symm ▸ Submodule.mem_top) g.val g.property

set_option maxHeartbeats 1300000 in
/-- An irreducible plane with cyclic quotient-action image admits the exact
index comparison. An active bottom has zero fixed space. A trivial bottom
allows the cyclic image to detect precisely the active projections. -/
theorem split_prime_power_total_comparison_two_of_irreducible_cyclic_image {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod q) = 1)
    (hirr : ∀ U : Submodule (ZMod p) (V ⧸ L),
      (∀ g, ∀ v ∈ U, quotientModuleAction ρ L hL g v ∈ U) → U = ⊥ ∨ U = ⊤)
    [IsCyclic (quotientModuleAction ρ L hL).range] :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let χ := β.rangeRestrict
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let C := Nat.card (Submodule F Q)
  let R := p ^ 2 + 1 + (p + 1) * p
  let D := Multiplicative Q × Multiplicative (Fin a → ZMod q)
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Finite β.range := Finite.of_surjective χ β.rangeRestrict_surjective
  by_cases hY : β.comp Y.subtype = 1
  swap
  · let : CommGroup β.range := IsCyclic.commGroup
    have hfix (g : G) (v : Q) (hv : v ∈ linear_fixed_submodule Y β) :
        β g v ∈ linear_fixed_submodule Y β := by
      intro y hy
      have hh : β y * β g = β g * β y :=
        congrArg Subtype.val (mul_comm (χ y) (χ g))
      change (β y * β g) v = β g v
      rw [hh]
      change β g (β y v) = β g v
      rw [hv y hy]
    exact ⟨D, inferInstance, split_prime_power_total_comparison_of_irreducible_and_invariant_bottom_fixed
      hG hc Y ρ L hL hi hY hirr hfix⟩
  have hker (J : Subgroup G) : J ≤ χ.ker ↔ β.comp J.subtype = 1 := by
    constructor
    · intro h
      apply MonoidHom.ext
      intro g
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp (h g.property))
    · intro h g hg
      exact MonoidHom.mem_ker.mpr (Subtype.ext (DFunLike.congr_fun h (⟨g, hg⟩ : J)))
  have hb (J : Subgroup G) :
      Nat.card {U : {U : Subgroup E // B ≤ U} // U.val.map SemidirectProduct.rightHom = J} ≤
        (if ¬ J ≤ χ.ker then max C R else C) := by
    by_cases hJ : J ≤ χ.ker
    · rw [if_neg (not_not.mpr hJ)]
      let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
      rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
      exact split_inactive_projection_coordinate_sum_le Y ρ L J
        ((saturatedProjectionAction_eq_one_iff_of_invariant ρ L hL J).mpr ((hker J).mp hJ))
    · rw [if_pos hJ]
      have h := split_projection_fiber_bound_of_one_dimensional_blocks_in_two
        hG hc Y ρ L (fun g _ => hL g) hi hd hm J
      dsimp only at h
      rwa [if_pos (show J ≤ linearSubspaceStabilizer ρ L from fun g _ => ⟨hL g, hL g⁻¹⟩)] at h
  have hcentral (h : ∀ J : Subgroup G, (if ¬ J ≤ χ.ker then max C R else C) ≤ C) :
      Nat.card D = B.index ∧ Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) :=
    split_prime_power_total_comparison_of_projection_bounds Y ρ L (fun g _ => hL g) hi
      (fun J => (hb J).trans (h J))
  by_cases hsize : C ≤ R
  swap
  · exact ⟨D, inferInstance, hcentral (fun J => by rw [max_eq_left (le_of_not_ge hsize)]; split <;> rfl)⟩
  by_cases hβ : β = 1
  · have hh (J : Subgroup G) : J ≤ χ.ker := (hker J).mpr (by simp [hβ])
    exact ⟨D, inferInstance, hcentral (fun J => by rw [if_neg (not_not.mpr (hh J))])⟩
  let : Nontrivial β.range := by
    by_contra! h
    apply hβ
    apply MonoidHom.ext
    intro g
    exact congrArg Subtype.val (Subsingleton.elim (χ g) 1)
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  let e : Q ≃ₗ[F] (F × F) := LinearEquiv.ofFinrankEq _ _
    (by rw [hd, Module.finrank_prod, Module.finrank_self])
  have hs := split_interval_card_le_of_marked_projection_bounds Y ρ L (fun g _ => hL g)
    (fun J => ¬ J ≤ χ.ker) C (R - C)
    (fun J => (hb J).trans_eq (by rw [max_eq_right hsize]; split <;> omega))
  refine split_prime_power_total_comparison_of_scalar_plane_and_marked_character hG hc Y ρ L
    (fun g _ => hL g) hi e (Module.finrank_self F) ψ hψ χ β.rangeRestrict_surjective ((hker Y).mpr hY) ?_ ?_
  · simpa only [Nat.mul_one, pow_one] using hsize
  · simpa only [Nat.mul_one, pow_one] using hs

/-- Averaging over a coprime projection gives an invariant complement to
each invariant coefficient subspace. -/
theorem exists_invariant_complement_of_coprime_action {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (U : Submodule (ZMod p) V)
    (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U) :
    ∃ W : Submodule (ZMod p) V, IsCompl U W ∧ ∀ g, ∀ v ∈ W, ρ g v ∈ W := by
  let F := ZMod p
  let π : Representation F G V := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ
  let P : Subrepresentation π := ⟨U, fun g _ hv => hU g _ hv⟩
  let : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc (⊤ : Subgroup G)
  have he : Nat.card (⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [← Nat.card_eq_fintype_card, he] at hr
  let : NeZero (Nat.card G : F) := ⟨hr⟩
  obtain ⟨W, hW⟩ := MonoidAlgebra.Submodule.exists_isCompl P.asSubmodule
  let W' := Subrepresentation.ofSubmodule' W
  have hh : IsCompl P W' :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := π)).symm.isCompl hW
  refine ⟨W'.toSubmodule, ?_, fun g _ hv => W'.apply_mem_toSubmodule g hv⟩
  exact ⟨by
    rw [disjoint_iff_inf_le]
    exact (disjoint_iff_inf_le.mp hh.disjoint : P ⊓ W' ≤ ⊥),
    by
    rw [codisjoint_iff_le_sup]
    exact (codisjoint_iff_le_sup.mp hh.codisjoint : ⊤ ≤ P ⊔ W')⟩

/-- A stable coefficient line acts by a scalar character in any linear
coordinate on the line. -/
theorem exists_scalar_character_of_invariant_line {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) (U : Submodule F V)
    (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U) (e : U ≃ₗ[F] F) :
    ∃ χ : G →* Fˣ, ∀ g (v : U), e ⟨ρ g v, hU g v v.property⟩ = (χ g : F) * e v := by
  let f (g : G) : F →ₗ[F] F :=
    e.toLinearMap.comp (((ρ g).toLinearMap.restrict (hU g)).comp e.symm.toLinearMap)
  have he (g : G) (v : U) : f g (e v) = e ⟨ρ g v, hU g v v.property⟩ := by
    change e ⟨ρ g (e.symm (e v)), _⟩ = _
    simp only [e.symm_apply_apply]
  have hs (g : G) (x : F) : f g x = f g 1 * x := by
    calc
      f g x = f g (x • (1 : F)) := by rw [smul_eq_mul, mul_one]
      _ = f g 1 * x := by rw [map_smul, smul_eq_mul, mul_comm]
  have hn (g : G) : f g 1 ≠ 0 := by
    intro hz
    have hh : e ⟨ρ g (e.symm 1), hU g _ (e.symm 1).property⟩ = e 0 := by
      rw [← he, e.apply_symm_apply, hz, map_zero]
    have hv : (e.symm 1 : V) = 0 := (ρ g).injective (by simpa using congrArg Subtype.val (e.injective hh))
    apply one_ne_zero (α := F)
    simpa only [e.apply_symm_apply, map_zero] using
      congrArg e (show e.symm 1 = 0 from Subtype.ext hv)
  let χ : G →* Fˣ :=
    { toFun := fun g => Units.mk0 (f g 1) (hn g)
      map_one' := by
        apply Units.ext
        change f 1 1 = 1
        rw [← e.apply_symm_apply 1, he]
        simp [map_one]
      map_mul' := fun g h => by
        apply Units.ext
        change f (g * h) 1 = f g 1 * f h 1
        rw [← hs]
        have hh := he h (e.symm 1)
        rw [e.apply_symm_apply] at hh
        rw [hh, he]
        conv_lhs => rw [← e.apply_symm_apply 1, he]
        simp only [map_mul, LinearEquiv.mul_apply] }
  exact ⟨χ, fun g v => (he g v).symm.trans (hs g (e v))⟩

/-- A reducible coprime plane action has two prime-field scalar coordinates. -/
theorem exists_two_scalar_characters_of_reducible_plane {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (ρ : G →* V ≃ₗ[ZMod p] V)
    (hd : Module.finrank (ZMod p) V = 2) (U : Submodule (ZMod p) V)
    (hU₀ : U ≠ ⊥) (hU₁ : U ≠ ⊤)
    (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U) :
    let F := ZMod p
    ∃ (e : V ≃ₗ[F] (F × F)) (χ₁ χ₂ : G →* Fˣ),
      ∀ g v, e (ρ g v) = ((χ₁ g : F) * (e v).1, (χ₂ g : F) * (e v).2) := by
  let F := ZMod p
  obtain ⟨W, hUW, hW⟩ := exists_invariant_complement_of_coprime_action hG hc ρ U hU
  have hUdim : Module.finrank F U = 1 := by
    have hl := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hU₀)
    rw [finrank_bot] at hl
    have hr := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hU₁)
    rw [finrank_top, hd] at hr
    change 0 < Module.finrank F U at hl
    change Module.finrank F U < 2 at hr
    omega
  have hWdim : Module.finrank F W = 1 := by
    have h : Module.finrank F U + Module.finrank F W = Module.finrank F V :=
      Submodule.finrank_add_eq_of_isCompl hUW
    rw [hUdim, hd] at h
    omega
  let eU : U ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (hUdim.trans (Module.finrank_self F).symm)
  let eW : W ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (hWdim.trans (Module.finrank_self F).symm)
  obtain ⟨χ₁, h₁⟩ := exists_scalar_character_of_invariant_line ρ U hU eU
  obtain ⟨χ₂, h₂⟩ := exists_scalar_character_of_invariant_line ρ W hW eW
  let a := U.prodEquivOfIsCompl W hUW
  let e := a.symm.trans (eU.prodCongr eW)
  refine ⟨e, χ₁, χ₂, fun g v => ?_⟩
  obtain ⟨⟨u, w⟩, rfl⟩ := a.surjective v
  let z : U × W := (⟨ρ g u, hU g u u.property⟩, ⟨ρ g w, hW g w w.property⟩)
  have hz : ρ g (a (u, w)) = a z := by
    change ρ g ((u : V) + w) = ρ g u + ρ g w
    rw [map_add]
  rw [hz]
  change (eU (a.symm (a z)).1, eW (a.symm (a z)).2) =
    ((χ₁ g : F) * eU (a.symm (a (u, w))).1, (χ₂ g : F) * eW (a.symm (a (u, w))).2)
  rw [a.symm_apply_apply, a.symm_apply_apply]
  exact Prod.ext (h₁ g u) (h₂ g w)

/-- A reducible coprime plane action has two invariant lines. The fixed space
of any subgroup is the sum of the lines on which that subgroup acts trivially. -/
theorem linear_fixed_submodule_invariant_of_reducible_plane {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (Y : Subgroup G)
    (hd : Module.finrank (ZMod p) V = 2) (U : Submodule (ZMod p) V)
    (hU₀ : U ≠ ⊥) (hU₁ : U ≠ ⊤)
    (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U) :
    ∀ g, ∀ v ∈ linear_fixed_submodule Y ρ, ρ g v ∈ linear_fixed_submodule Y ρ := by
  obtain ⟨e, χ₁, χ₂, he⟩ :=
    exists_two_scalar_characters_of_reducible_plane hG hc ρ hd U hU₀ hU₁ hU
  intro g v hv y hy
  have hh : ρ y (ρ g v) = ρ g (ρ y v) := by
    apply e.injective
    simp only [he]
    exact Prod.ext (mul_left_comm _ _ _) (mul_left_comm _ _ _)
  rw [hh, hv y hy]

set_option maxHeartbeats 1300000 in
/-- For an irreducible plane with active bottom, reducible projections
lie in the proper stabilizer of the bottom-fixed line. All other fibers
fit in the central weight. -/
theorem split_prime_power_total_comparison_two_of_irreducible_active_bottom {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod q) = 1)
    (hirr : ∀ U : Submodule (ZMod p) (V ⧸ L),
      (∀ g, ∀ v ∈ U, quotientModuleAction ρ L hL g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let S := linearSubspaceStabilizer β A
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  by_cases hA : A = ⊥
  · exact ⟨Multiplicative Q × Multiplicative (Fin a → ZMod q), inferInstance,
      split_prime_power_total_comparison_of_invariant_fixed_eq_bot hG hc Y ρ L hL hi hA⟩
  have hA' : A ≠ ⊤ := by
    intro ht
    apply hY
    ext g v
    exact (show v ∈ A from ht.symm ▸ Submodule.mem_top) g.val g.property
  have hS : S ≠ ⊤ := by
    intro h
    exact (hirr A (fun g => (show g ∈ S from h.symm ▸ Subgroup.mem_top g).1)).elim hA hA'
  have hYS : Y ≤ S := by
    intro y hy
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · change β y v ∈ A
      rwa [show β y v = v from hv y hy]
    · change β y⁻¹ v ∈ A
      rwa [show β y⁻¹ v = v from hv y⁻¹ (Y.inv_mem hy)]
  have hred (J : Subgroup G) (hYJ : Y ≤ J) (U : Submodule F Q) (hU₀ : U ≠ ⊥) (hU₁ : U ≠ ⊤)
      (hU : ∀ g ∈ J, ∀ v ∈ U, β g v ∈ U) : J ≤ S := by
    let τ := β.comp J.subtype
    have hfix := linear_fixed_submodule_invariant_of_reducible_plane (hG.to_subgroup J) hc
      τ (Y.subgroupOf J) hd U hU₀ hU₁ (fun g => hU g.val g.property)
    have he : linear_fixed_submodule (Y.subgroupOf J) τ = A := by
      ext v
      exact ⟨fun h y hy => h ⟨y, hYJ hy⟩ hy, fun h y hy => h y.val hy⟩
    rw [he] at hfix
    exact fun g hg => ⟨hfix ⟨g, hg⟩, hfix ⟨g⁻¹, J.inv_mem hg⟩⟩
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  refine split_prime_power_total_comparison_of_scalar_plane_and_proper_subgroup hc Y ρ L
    (fun g _ => hL g) hi (Module.finrank_self F) (show Module.finrank F Q = 2 * 1 by simpa using hd)
    ψ hψ S hYS hS ?_
  intro J
  dsimp only
  rw [pow_one, mul_one]
  by_cases hJ : J ≤ S
  · rw [if_pos hJ]
    have hb := split_projection_fiber_bound_of_one_dimensional_blocks_in_two
      hG hc Y ρ L (fun g _ => hL g) hi hd hm J
    dsimp only at hb
    rwa [if_pos (show J ≤ linearSubspaceStabilizer ρ L from fun g _ => ⟨hL g, hL g⁻¹⟩)] at hb
  · rw [if_neg hJ]
    by_cases hYJ : Y ≤ J
    · apply split_projection_fiber_bound_of_irreducible_plane_active_bottom hc Y ρ L hL hi hd hY J
      intro U hU
      by_contra! h
      exact hJ (hred J hYJ U h.1 h.2 hU)
    · have hEmpty : IsEmpty {K : {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) //
            splitCoordinateSubgroup Y ρ L (fun g _ => hL g) ≤ K} //
          K.val.map SemidirectProduct.rightHom = J} :=
        ⟨fun K => hYJ (K.property ▸ (splitIntervalCoordinates Y ρ L (fun g _ => hL g) K.val).property.1)⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _

/-- A reducible invariant coefficient plane admits the exact-index
comparison even at projected prime two. -/
theorem split_prime_power_total_comparison_two_of_invariant_reducible {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod q) = 1)
    (U : Submodule (ZMod p) (V ⧸ L)) (hU₀ : U ≠ ⊥) (hU₁ : U ≠ ⊤)
    (hU : ∀ g, ∀ v ∈ U, quotientModuleAction ρ L hL g v ∈ U) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  obtain ⟨e, χ₁, χ₂, he⟩ := exists_two_scalar_characters_of_reducible_plane
    hG hc (quotientModuleAction ρ L hL) hd U hU₀ hU₁ hU
  exact split_prime_power_total_comparison_two_of_invariant_diagonal hG hc Y ρ L hL hi hd hm e χ₁ χ₂ he

/-- A diagonal plane with distinct characters has at most its two
coordinate lines as invariant lines. -/
theorem card_invariant_lines_le_two_of_distinct_scalar_characters {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (ρ : G →* V ≃ₗ[F] V) (e : V ≃ₗ[F] (F × F)) (χ₁ χ₂ : G →* Fˣ)
    (he : ∀ g v, e (ρ g v) = ((χ₁ g : F) * (e v).1, (χ₂ g : F) * (e v).2))
    (hχ : χ₁ ≠ χ₂) :
    Nat.card {D : Submodule F V // Module.finrank F D = 1 ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D} ≤ 2 := by
  classical
  let I := {D : Submodule F V // Module.finrank F D = 1 ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  let U := (LinearMap.fst F F F).ker
  let W := (LinearMap.snd F F F).ker
  have hU : Module.finrank F U = 1 :=
    (congrArg (fun D : Submodule F (F × F) => Module.finrank F D) (LinearMap.ker_fst F F F)).trans
      ((LinearMap.finrank_range_of_inj (f := LinearMap.inr F F F) LinearMap.inr_injective).trans
        (Module.finrank_self F))
  have hW : Module.finrank F W = 1 :=
    (congrArg (fun D : Submodule F (F × F) => Module.finrank F D) (LinearMap.ker_snd F F F)).trans
      ((LinearMap.finrank_range_of_inj (f := LinearMap.inl F F F) LinearMap.inl_injective).trans
        (Module.finrank_self F))
  have hclasses (z : I) : z.val.map e.toLinearMap = U ∨ z.val.map e.toLinearMap = W := by
    let D := z.val
    let B := D.map e.toLinearMap
    have hB : Module.finrank F B = 1 := (e.finrank_map_eq D).trans z.property.1
    have hb : B ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hB
      omega
    obtain ⟨x, hx, hx₀⟩ := B.ne_bot_iff.mp hb
    obtain ⟨g, hg⟩ : ∃ g, (χ₁ g : F) ≠ (χ₂ g : F) := by
      by_contra! h
      exact hχ (MonoidHom.ext fun g => Units.ext (h g))
    have hxg : ((χ₁ g : F) * x.1, (χ₂ g : F) * x.2) ∈ B := by
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
      change ((χ₁ g : F) * (e v).1, (χ₂ g : F) * (e v).2) ∈ B
      rw [← he]
      exact Submodule.mem_map.mpr ⟨ρ g v, z.property.2 g v hv, rfl⟩
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hB hx hx₀
    by_cases hfst : x.1 = 0
    · left
      apply Submodule.eq_of_le_of_finrank_le _ (hU.trans hB.symm).le
      rw [hspan]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hfst)
    · right
      have hsnd : x.2 = 0 := by
        let y := ((χ₁ g : F) * x.1, (χ₂ g : F) * x.2) - (χ₁ g : F) • x
        have hy : y ∈ B := B.sub_mem hxg (B.smul_mem _ hx)
        rw [hspan] at hy
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
        have hcf : c * x.1 = 0 := by
          have h := congrArg Prod.fst hc
          change c * x.1 = (χ₁ g : F) * x.1 - (χ₁ g : F) * x.1 at h
          rwa [sub_self] at h
        have hc₀ : c = 0 := (mul_eq_zero.mp hcf).resolve_right hfst
        have h := congrArg Prod.snd hc
        change c * x.2 = (χ₂ g : F) * x.2 - (χ₁ g : F) * x.2 at h
        rw [hc₀, zero_mul, ← sub_mul] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hg.symm)
      apply Submodule.eq_of_le_of_finrank_le _ (hW.trans hB.symm).le
      rw [hspan]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hsnd)
  let f (z : I) : Bool := decide (z.val.map e.toLinearMap = U)
  have hf : Function.Injective f := by
    intro x y heq
    have hxy : x.val.map e.toLinearMap = U ↔ y.val.map e.toLinearMap = U :=
      decide_eq_decide.mp heq
    apply Subtype.ext
    apply Submodule.map_injective_of_injective e.injective
    by_cases hx : x.val.map e.toLinearMap = U
    · exact hx.trans (hxy.mp hx).symm
    · exact ((hclasses x).resolve_left hx).trans ((hclasses y).resolve_left (fun hy => hx (hxy.mpr hy))).symm
  exact (Nat.card_le_card_of_injective f hf).trans_eq (by simp)

set_option maxHeartbeats 1300000 in
/-- If a projection moves both lines through distinct scalar characters,
only two line intersections can contribute. Its fiber is at most
the zero-intersection weight plus two line weights and one. -/
theorem split_projection_fiber_bound_of_distinct_moving_scalar_lines {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod q) = 1)
    (J : Subgroup G) (e : (V ⧸ L) ≃ₗ[ZMod p] (ZMod p × ZMod p))
    (χ₁ χ₂ : J →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g.val v) =
      ((χ₁ g : ZMod p) * (e v).1, (χ₂ g : ZMod p) * (e v).2))
    (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (hχ : χ₁ ≠ χ₂) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      p ^ 2 + 1 + 2 * p := by
  let F := ZMod p
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  let A := linear_fixed_submodule (⊤ : Subgroup J) τ
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  have hML : M = L :=
    le_antisymm (invariantSpan_le σ le_rfl (fun g => hL g.val)) (le_invariantSpan σ L)
  let t := Submodule.quotEquivOfEq M L hML
  let e' := t.trans e
  have he' (g : J) (v : V ⧸ M) :
      e' (τ g v) = ((χ₁ g : F) * (e' v).1, (χ₂ g : F) * (e' v).2) := by
    obtain ⟨x, rfl⟩ := M.mkQ_surjective v
    exact he g (L.mkQ x)
  have hc₁ : χ₁.comp (⊤ : Subgroup J).subtype ≠ 1 := by
    intro h
    exact h₁ (MonoidHom.ext fun g => DFunLike.congr_fun h (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup J)))
  have hc₂ : χ₂.comp (⊤ : Subgroup J).subtype ≠ 1 := by
    intro h
    exact h₂ (MonoidHom.ext fun g => DFunLike.congr_fun h (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup J)))
  have hA : A = ⊥ := by
    apply Submodule.map_injective_of_injective e'.injective
    change (linear_fixed_submodule (⊤ : Subgroup J) τ).map e'.toLinearMap = _
    rw [map_fixed_submodule_eq_prod_of_scalar_characters τ _ e' χ₁ χ₂ he',
      if_neg hc₁, if_neg hc₂, Submodule.prod_bot, Submodule.map_bot]
  have hA' : Module.finrank F A = 0 := Submodule.finrank_eq_zero.mpr hA
  have hM : Module.finrank F (V ⧸ M) = 2 := t.finrank_eq.trans hd
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hAW : Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) :=
    Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
  have hW : Module.finrank F W = 2 * orderOf (p : ZMod q) := by rw [hm]; omega
  have hlines := card_invariant_lines_le_two_of_distinct_scalar_characters τ e' χ₁ χ₂ he' hχ
  have hn : Nat.card {D : Submodule F (V ⧸ M) // D ≤ W ∧
      Module.finrank F D = orderOf (p : ZMod q) ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D} ≤ 2 := by
    rw [hm]
    exact (Nat.card_le_card_of_injective
      (fun D : {D : Submodule F (V ⧸ M) // D ≤ W ∧ Module.finrank F D = 1 ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D} =>
        (⟨D.val, D.property.2⟩ : {D : Submodule F (V ⧸ M) // Module.finrank F D = 1 ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}))
      (fun _ _ h => Subtype.ext (congrArg (fun D : {D : Submodule F (V ⧸ M) //
        Module.finrank F D = 1 ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D} => D.val) h))).trans hlines
  have hcount := split_projection_coordinate_sum_le_of_two_moving_blocks_of_middle_count hG hc Y ρ L J
    (by omega) hW (p ^ 2) 2
    (fun z _ => (splitCoordinateMultiplicity_le_prime_pow_relative_dimension Y ρ L z.val).trans_eq (by rw [hd])) hn
  have hcard := card_submodule_le_rank_count_mul_pow (V := A) (p := p)
  change Nat.card (Submodule F A) ≤ (Module.finrank F A + 1) *
    p ^ (Module.finrank F A * (Module.finrank F A / 2)) at hcard
  rw [hA'] at hcard
  change Nat.card (Submodule F A) ≤ 1 at hcard
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
  refine hcount.trans ?_
  change Nat.card (Submodule F A) * (p ^ 2 + 1 + 2 * p ^ orderOf (p : ZMod q)) ≤ _
  rw [hm, pow_one]
  simpa only [one_mul] using Nat.mul_le_mul_right (p ^ 2 + 1 + 2 * p) hcard

set_option maxHeartbeats 1300000 in
/-- A projection containing a nonscalar action fits the sharper plane
weight. Irreducible projections have at most two kernel intersections,
and reducible nonscalar projections have distinct scalar characters. -/
theorem split_projection_fiber_bound_of_nonscalar_plane {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod q) = 1)
    (J : Subgroup G)
    (hJ : ¬ J ≤ (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      (quotientModuleAction ρ L hL)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      p ^ 2 + 1 + 2 * p := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let τ := β.comp J.subtype
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  by_cases hirr : ∀ U : Submodule F Q,
      (∀ j ∈ J, ∀ v ∈ U, β j v ∈ U) → U = ⊥ ∨ U = ⊤
  · have hQ : Nat.card Q = p ^ 2 := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hd, ZMod.card]
    have hcard : Nat.card (linear_fixed_submodule Y β) ≤ p ^ 2 :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hQ
    exact (split_projection_fiber_bound_of_irreducible_quotient hc Y ρ L hL hi J hirr).trans
      ((Nat.add_le_add_right hcard 1).trans (Nat.le_add_right _ _))
  push Not at hirr
  obtain ⟨U, hU, hU₀, hU₁⟩ := hirr
  obtain ⟨e, χ₁, χ₂, he⟩ := exists_two_scalar_characters_of_reducible_plane
    (hG.to_subgroup J) hc τ hd U hU₀ hU₁ (fun g => hU g.val g.property)
  have hχ : χ₁ ≠ χ₂ := by
    intro hh
    apply hJ
    intro g hg
    refine ⟨χ₂ ⟨g, hg⟩, ?_⟩
    ext v
    apply e.injective
    change e ((χ₂ ⟨g, hg⟩ : F) • v) = e (τ ⟨g, hg⟩ v)
    rw [map_smul, he, hh]
    rfl
  have hl : (⊤ : Submodule (ZMod p) (ZMod p)).prod
      (⊥ : Submodule (ZMod p) (ZMod p)) = (LinearMap.snd F F F).ker := by
    ext x
    simp only [Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, true_and,
      LinearMap.mem_ker, LinearMap.snd_apply]
  have hr : (⊥ : Submodule (ZMod p) (ZMod p)).prod
      (⊤ : Submodule (ZMod p) (ZMod p)) = (LinearMap.fst F F F).ker := by
    ext x
    simp only [Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot, and_true,
      LinearMap.mem_ker, LinearMap.fst_apply]
  by_cases h₁ : χ₁ = 1 <;> by_cases h₂ : χ₂ = 1
  · exact (hχ (h₁.trans h₂.symm)).elim
  · have hfix : Module.finrank F (linear_fixed_submodule J β) = 1 := by
      have hh : linear_fixed_submodule J β = linear_fixed_submodule (⊤ : Subgroup J) τ := by
        ext v
        exact ⟨fun h g _ => h g.val g.property, fun h g hg => h ⟨g, hg⟩ (Subgroup.mem_top _)⟩
      have h₂' : χ₂.comp (⊤ : Subgroup J).subtype ≠ 1 :=
        fun h => h₂ (MonoidHom.ext fun g => DFunLike.congr_fun h (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup J)))
      rw [hh, ← LinearEquiv.finrank_map_eq e, map_fixed_submodule_eq_prod_of_scalar_characters τ _ e χ₁ χ₂ he,
        if_pos (by simp [h₁]), if_neg h₂',
        hl,
        LinearMap.ker_snd, LinearMap.finrank_range_of_inj (f := LinearMap.inl F F F) LinearMap.inl_injective,
        Module.finrank_self]
    exact (split_projection_fiber_bound_of_invariant_fixed_line hG hc Y ρ L hL hi hd hm J hfix).trans
      (by have hp := (Fact.out : p.Prime).two_le; nlinarith)
  · have hfix : Module.finrank F (linear_fixed_submodule J β) = 1 := by
      have hh : linear_fixed_submodule J β = linear_fixed_submodule (⊤ : Subgroup J) τ := by
        ext v
        exact ⟨fun h g _ => h g.val g.property, fun h g hg => h ⟨g, hg⟩ (Subgroup.mem_top _)⟩
      have h₁' : χ₁.comp (⊤ : Subgroup J).subtype ≠ 1 :=
        fun h => h₁ (MonoidHom.ext fun g => DFunLike.congr_fun h (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup J)))
      rw [hh, ← LinearEquiv.finrank_map_eq e, map_fixed_submodule_eq_prod_of_scalar_characters τ _ e χ₁ χ₂ he,
        if_neg h₁', if_pos (by simp [h₂]),
        hr,
        LinearMap.ker_fst, LinearMap.finrank_range_of_inj (f := LinearMap.inr F F F) LinearMap.inr_injective,
        Module.finrank_self]
    exact (split_projection_fiber_bound_of_invariant_fixed_line hG hc Y ρ L hL hi hd hm J hfix).trans
      (by have hp := (Fact.out : p.Prime).two_le; nlinarith)
  · exact split_projection_fiber_bound_of_distinct_moving_scalar_lines hG hc Y ρ L hL hi hd hm J
      e χ₁ χ₂ he h₁ h₂ hχ

/-- Adjoining a coordinate produces the subspaces in the hyperplane and
one distinct extension for each coset of each hyperplane subspace. -/
theorem card_submodule_prod_field_ge_coset_sum {F V : Type*}
    [Field F] [Finite F] [AddCommGroup V] [Finite V] [Module F V] :
    let _ : Fintype (Submodule F V) := Fintype.ofFinite _
    Nat.card (Submodule F V) + (∑ U : Submodule F V, Nat.card (V ⧸ U)) ≤
      Nat.card (Submodule F (V × F)) := by
  classical
  let I := Submodule F V
  let : Fintype I := Fintype.ofFinite _
  let f (z : I ⊕ (Σ U : I, V ⧸ U)) : Submodule F (V × F) :=
    z.elim (fun U => U.prod ⊥) (fun z =>
      (F ∙ (z.2, (1 : F))).comap (z.1.mkQ.prodMap (LinearMap.id : F →ₗ[F] F)))
  have hline (z : Σ U : I, V ⧸ U) (v : V) (x : F) :
      (v, x) ∈ f (.inr z) ↔ z.1.mkQ v = x • z.2 := by
    change (z.1.mkQ v, x) ∈ F ∙ (z.2, (1 : F)) ↔ _
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      have hh := congrArg Prod.snd hc
      change c * 1 = x at hh
      rw [mul_one] at hh
      exact (congrArg Prod.fst hc).symm.trans (congrArg (fun r : F => r • z.2) hh)
    · intro h
      exact ⟨x, Prod.ext h.symm (mul_one x)⟩
  have hzero (z : Σ U : I, V ⧸ U) (v : V) : (v, 0) ∈ f (.inr z) ↔ v ∈ z.1 := by
    rw [hline, zero_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hinj : Function.Injective f := by
    intro x y he
    cases x with
    | inl U =>
      cases y with
      | inl W =>
        congr 1
        ext v
        have h : (v, (0 : F)) ∈ f (.inl U) ↔ (v, (0 : F)) ∈ f (.inl W) := by rw [he]
        exact ⟨fun hv => (h.mp ⟨hv, Submodule.zero_mem _⟩).1,
          fun hv => (h.mpr ⟨hv, Submodule.zero_mem _⟩).1⟩
      | inr z =>
        obtain ⟨v, hv⟩ := z.1.mkQ_surjective z.2
        have h := (hline z v 1).mpr (hv.trans (one_smul _ _).symm)
        rw [← he] at h
        exact (one_ne_zero (show (1 : F) = 0 from h.2)).elim
    | inr z =>
      cases y with
      | inl U =>
        obtain ⟨v, hv⟩ := z.1.mkQ_surjective z.2
        have h := (hline z v 1).mpr (hv.trans (one_smul _ _).symm)
        rw [he] at h
        exact (one_ne_zero (show (1 : F) = 0 from h.2)).elim
      | inr t =>
        congr 1
        obtain ⟨U, u⟩ := z
        obtain ⟨W, w⟩ := t
        have hUW : U = W := by
          ext v
          rw [← hzero ⟨U, u⟩, he, hzero]
        subst W
        obtain ⟨v, hv⟩ := U.mkQ_surjective u
        have h := (hline ⟨U, u⟩ v 1).mpr (hv.trans (one_smul _ _).symm)
        rw [he] at h
        have hw := (hline ⟨U, w⟩ v 1).mp h
        change U.mkQ v = (1 : F) • w at hw
        rw [one_smul, hv] at hw
        rw [hw]
  let (U : I) : Finite (V ⧸ U) := Finite.of_surjective U.mkQ U.mkQ_surjective
  have hh := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_sum, Nat.card_sigma] at hh
  exact hh

/-- Once a binary hyperplane has dimension at least two, adjoining one
coordinate more than triples its subspace count. -/
theorem triple_card_submodule_add_one_le_prod_binary {V : Type*}
    [AddCommGroup V] [Finite V] [Module (ZMod 2) V] (hd : 2 ≤ Module.finrank (ZMod 2) V) :
    3 * Nat.card (Submodule (ZMod 2) V) + 1 ≤ Nat.card (Submodule (ZMod 2) (V × ZMod 2)) := by
  classical
  let F := ZMod 2
  let I := Submodule F V
  let : Fintype I := Fintype.ofFinite _
  have hb (U : I) : 2 + (if U = ⊥ then 2 else 0) ≤ Nat.card (V ⧸ U) + (if U = ⊤ then 1 else 0) := by
    let : Finite (V ⧸ U) := Finite.of_surjective U.mkQ U.mkQ_surjective
    let : Fintype (V ⧸ U) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    by_cases h : U = ⊥
    · have hq : 2 ≤ Module.finrank F (V ⧸ U) := by
        have hh := U.finrank_quotient_add_finrank
        have hz : Module.finrank F U = 0 := Submodule.finrank_eq_zero.mpr h
        change Module.finrank F (V ⧸ U) + Module.finrank F U = Module.finrank F V at hh
        simpa only [hz, add_zero] using hh.ge.trans' hd
      rw [if_pos h]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hq).trans (Nat.le_add_right _ _)
    · rw [if_neg h, add_zero]
      by_cases ht : U = ⊤
      · rw [if_pos ht]
        have hpos : 0 < 2 ^ Module.finrank F (V ⧸ U) := by positivity
        omega
      · rw [if_neg ht, add_zero]
        have hh := U.finrank_quotient_add_finrank
        have hu := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
        rw [finrank_top] at hu
        change Module.finrank F (V ⧸ U) + Module.finrank F U = Module.finrank F V at hh
        exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ Module.finrank F (V ⧸ U) by omega))
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun U _ => hb U)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  have h := card_submodule_prod_field_ge_coset_sum (F := F) (V := V)
  have hz : (∑ U : I, if U = ⊥ then (2 : ℕ) else 0) = 2 :=
    Fintype.sum_ite_eq' (⊥ : I) (fun _ => 2)
  have ht : (∑ U : I, if U = ⊤ then (1 : ℕ) else 0) = 1 :=
    Fintype.sum_ite_eq' (⊤ : I) (fun _ => 1)
  rw [hz, ht] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_id] at hs
  change Nat.card I + (∑ U : I, Nat.card (V ⧸ U)) ≤ _ at h
  change 3 * Nat.card I + 1 ≤ Nat.card (Submodule F (V × F))
  omega

/-- For a binary ambient space of dimension at least three, the loss from
a codimension-two restriction dominates eight thirds of the hyperplane count. -/
theorem binary_codim_two_subspace_count_gap {V : Type*}
    [AddCommGroup V] [Finite V] [Module (ZMod 2) V] (hd : 1 ≤ Module.finrank (ZMod 2) V) :
    8 * Nat.card (Submodule (ZMod 2) (V × ZMod 2)) + 3 * Nat.card (Submodule (ZMod 2) V) ≤
      3 * Nat.card (Submodule (ZMod 2) ((V × ZMod 2) × ZMod 2)) := by
  let F := ZMod 2
  have he : Module.finrank F (V × F) = Module.finrank F V + 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hbig := triple_card_submodule_add_one_le_prod_binary
    (V := V × F) (show 2 ≤ Module.finrank F (V × F) by rw [he]; change 1 ≤ Module.finrank F V at hd; omega)
  change _ ≤ 3 * Nat.card (Submodule F ((V × F) × F))
  change 8 * Nat.card (Submodule F (V × F)) + 3 * Nat.card (Submodule F V) ≤ _
  change 3 * Nat.card (Submodule F (V × F)) + 1 ≤ Nat.card (Submodule F ((V × F) × F)) at hbig
  by_cases h : 2 ≤ Module.finrank F V
  · have hsmall := triple_card_submodule_add_one_le_prod_binary (V := V) h
    change 3 * Nat.card (Submodule F V) + 1 ≤ Nat.card (Submodule F (V × F)) at hsmall
    omega
  · have heq : Module.finrank F V = 1 := by change 1 ≤ Module.finrank F V at hd; omega
    have hsmall := card_submodule_le_two_of_finrank_le_one heq.le
    have hmiddle := prime_add_three_le_card_submodules_finrank_two
      (p := 2) (V := V × F) (by rw [he, heq])
    change Nat.card (Submodule F V) ≤ 2 at hsmall
    change 5 ≤ Nat.card (Submodule F (V × F)) at hmiddle
    omega

/-- For an odd coefficient prime, the sharper nonscalar weight and
the codimension-two count fit the scalar model's marked hyperplane count. -/
theorem binary_plane_weight_comparison {p C s t u : ℕ} (hp : 3 ≤ p)
    (hC : p + 3 ≤ C) (hgap : 8 * t + 3 * s ≤ 3 * u) :
    let R := p ^ 2 + 1 + (p + 1) * p
    let T := p ^ 2 + 1 + 2 * p
    T * u + (R - T) * s ≤ C * u + (R - C) * (u - t) ∨ R ≤ C := by
  let R := p ^ 2 + 1 + (p + 1) * p
  let T := p ^ 2 + 1 + 2 * p
  change T * u + (R - T) * s ≤ C * u + (R - C) * (u - t) ∨ R ≤ C
  by_cases h : R ≤ C
  · exact Or.inr h
  left
  have hCR : C ≤ R := le_of_lt (lt_of_not_ge h)
  have hTR : T ≤ R := by dsimp [T, R]; nlinarith [Nat.mul_le_mul_right p hp]
  have h₁ : 3 * (R - C) ≤ 8 * (R - T) := by
    have hh : 3 * R + 8 * T ≤ 8 * R + 3 * C := by
      dsimp [R, T]
      nlinarith [Nat.mul_le_mul_right p hp]
    omega
  have htu : t ≤ u := by omega
  have h₂ := Nat.mul_le_mul_right t h₁
  have h₃ := Nat.mul_le_mul_left (R - T) hgap
  simp only [Nat.mul_add, ← Nat.mul_assoc] at h₃
  have h₄ : 3 * ((R - C) * t + (R - T) * s) ≤ 3 * ((R - T) * u) := by
    have h₅ : 3 * (R - C) * t ≤ (R - T) * 8 * t := by rwa [Nat.mul_comm (R - T) 8]
    have h₆ := Nat.add_le_add_right h₅ ((R - T) * 3 * s)
    simpa only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 3 (R - T)] using h₆.trans h₃
  have h₅ := Nat.le_of_mul_le_mul_left h₄ (by decide : 0 < 3)
  have hc : C + (R - C) = R := Nat.add_sub_of_le hCR
  have ht : T + (R - T) = R := Nat.add_sub_of_le hTR
  have he : T * u + (R - T) * u = C * u + (R - C) * u := by
    rw [← Nat.add_mul, ← Nat.add_mul, hc, ht]
  rw [Nat.mul_sub_left_distrib]
  have hbound := Nat.mul_le_mul_left (R - C) htu
  omega

/-- For the binary hyperplane character, inactive model projections inject
into the subgroup lattice of the unmarked coordinates. -/
theorem card_inactive_last_coordinate_projections_le {H A : Type*} {q : ℕ}
    [Group H] [AddCommGroup A] [Finite A]
    (ψ : Multiplicative (ZMod q) →* H) (hψ : Function.Injective ψ) :
    let T := Multiplicative (A × ZMod q)
    let pr : T →* Multiplicative (ZMod q) :=
      { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
        map_one' := rfl, map_mul' := fun _ _ => rfl }
    Nat.card {J : Subgroup T // (ψ.comp pr).comp J.subtype = 1} ≤
      Nat.card (Subgroup (Multiplicative A)) := by
  let T := Multiplicative (A × ZMod q)
  let pr : T →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let ι : Multiplicative A →* T :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x, 0),
      map_one' := rfl, map_mul' := fun x y => by
        change (Multiplicative.toAdd x + Multiplicative.toAdd y, (0 : ZMod q)) =
          (Multiplicative.toAdd x + Multiplicative.toAdd y, 0 + 0)
        rw [zero_add] }
  let I := {J : Subgroup T // (ψ.comp pr).comp J.subtype = 1}
  let f (J : I) := J.val.comap ι
  have hz (J : I) (x : T) (hx : x ∈ J.val) : (Multiplicative.toAdd x).2 = 0 := by
    have hh := DFunLike.congr_fun J.property (⟨x, hx⟩ : J.val)
    exact hψ (hh.trans (map_one ψ).symm)
  exact Nat.card_le_card_of_injective f (fun J K h => Subtype.ext (by
    ext x
    have hh : ι (Multiplicative.ofAdd (Multiplicative.toAdd x).1) ∈ J.val ↔
        ι (Multiplicative.ofAdd (Multiplicative.toAdd x).1) ∈ K.val :=
      show _ ∈ f J ↔ _ ∈ f K by rw [h]
    have he (hx : (Multiplicative.toAdd x).2 = 0) : ι (Multiplicative.ofAdd (Multiplicative.toAdd x).1) = x :=
      Prod.ext rfl hx.symm
    exact ⟨fun hx => he (hz J x hx) ▸ hh.mp (he (hz J x hx) |>.symm ▸ hx),
      fun hx => he (hz K x hx) ▸ hh.mpr (he (hz K x hx) |>.symm ▸ hx)⟩))

theorem card_inactive_binary_projections_le {H A : Type*}
    [Group H] [AddCommGroup A] [Finite A]
    (ψ : Multiplicative (ZMod 2) →* H) (hψ : Function.Injective ψ) :
    let T := Multiplicative (A × ZMod 2)
    let pr : T →* Multiplicative (ZMod 2) :=
      { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
        map_one' := rfl, map_mul' := fun _ _ => rfl }
    Nat.card {J : Subgroup T // (ψ.comp pr).comp J.subtype = 1} ≤
      Nat.card (Subgroup (Multiplicative A)) :=
  card_inactive_last_coordinate_projections_le ψ hψ

set_option maxHeartbeats 2000000 in
/-- If the scalar preimage costs at least two binary coordinates, the
scalar plane comparison absorbs the nonscalar fibers. -/
theorem split_prime_power_total_comparison_two_of_scalar_preimage_index_ge_four {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p b : ℕ} [Fact p.Prime] (hp : 3 ≤ p) [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ (b + 2)) (hb : 1 ≤ b)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod 2) = 1)
    (hYS : Y ≤ (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      (quotientModuleAction ρ L hL))
    (hS : 4 ≤ ((extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      (quotientModuleAction ρ L hL)).index) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let F₂ := ZMod 2
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let Z := {U : Subgroup E // B ≤ U}
  let S := (extensionFieldUnitAction F F Q).range.comap (quotientModuleAction ρ L hL)
  let I := {J : Subgroup G // Y ≤ J}
  let I₀ := {J : I // J.val ≤ S}
  let C := Nat.card (Submodule F Q)
  let R := p ^ 2 + 1 + (p + 1) * p
  let N := p ^ 2 + 1 + 2 * p
  let W := Fin b → F₂
  let W₁ := W × F₂
  let W₂ := W₁ × F₂
  let T := Multiplicative W₂
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  have hnR : N ≤ R := by dsimp [N, R]; nlinarith [Nat.mul_le_mul_right p hp]
  have hfull (J : Subgroup G) :
      Nat.card {U : Z // U.val.map SemidirectProduct.rightHom = J} ≤ max C R := by
    have hh := split_projection_fiber_bound_of_one_dimensional_blocks_in_two
      hG hc Y ρ L (fun g _ => hL g) hi hd hm J
    dsimp only at hh
    rwa [if_pos (show J ≤ linearSubspaceStabilizer ρ L from fun g _ => ⟨hL g, hL g⁻¹⟩)] at hh
  by_cases hCR : C < R
  swap
  · have hh (J : Subgroup G) := (hfull J).trans_eq (max_eq_left (le_of_not_gt hCR))
    exact ⟨Multiplicative Q × Multiplicative (Fin (b + 2) → F₂), inferInstance,
      split_prime_power_total_comparison_of_projection_bounds Y ρ L (fun g _ => hL g) hi hh⟩
  have hsource : Nat.card Z ≤ N * Nat.card I + (R - N) * Nat.card I₀ := by
    apply split_interval_card_le_of_marked_projection_bounds Y ρ L (fun g _ => hL g) (fun J => J ≤ S)
    intro J
    dsimp only
    by_cases hJ : J ≤ S
    · exact (hfull J).trans_eq (by rw [max_eq_right hCR.le, if_pos hJ]; omega)
    · rw [if_neg hJ, add_zero]
      exact split_projection_fiber_bound_of_nonscalar_plane hG hc Y ρ L hL hi hd hm J hJ
  have hSub (X : Type) [AddCommGroup X] [Module F₂ X] :
      Nat.card (Subgroup (Multiplicative X)) = Nat.card (Submodule F₂ X) :=
    Nat.card_congr (AddSubgroup.toSubgroup.toEquiv.symm.trans (AddSubgroup.toZModSubmodule 2).toEquiv)
  have hW : Module.finrank F₂ W = b := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hW₂ : Module.finrank F₂ W₂ = b + 2 := by
    change Module.finrank F₂ ((W × F₂) × F₂) = _
    rw [Module.finrank_prod, Module.finrank_prod, hW, Module.finrank_self]
  have hI : Nat.card I ≤ Nat.card (Submodule F₂ W₂) := by
    obtain ⟨e, _⟩ := prime_power_interval_rank_embedding Y hi
    let f : (Fin (b + 2) → F₂) ≃ₗ[F₂] W₂ := LinearEquiv.ofFinrankEq _ _
      (by rw [hW₂, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    exact (Finite.card_le_of_embedding e).trans_eq
      ((Nat.card_congr f.toAddEquiv.toMultiplicative.mapSubgroup.toEquiv).trans (hSub W₂))
  obtain ⟨c, _, hcS⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
    (hi ▸ Subgroup.relIndex_dvd_index_of_le hYS)
  have hcb : c ≤ b := by
    have h := Subgroup.relIndex_mul_index hYS
    rw [hcS, hi] at h
    have hh := (Nat.mul_le_mul_left (2 ^ c) hS).trans_eq h
    change 2 ^ c * 2 ^ 2 ≤ 2 ^ (b + 2) at hh
    rw [← pow_add] at hh
    exact Nat.le_of_add_le_add_right ((pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hh)
  have hI₀ : Nat.card I₀ ≤ Nat.card (Submodule F₂ W) :=
    (card_projection_interval_inside_le_elementary Y S hcS hcb).trans_eq (hSub W)
  have hgap := binary_codim_two_subspace_count_gap (V := W) (by rwa [hW])
  have hC : p + 3 ≤ C := prime_add_three_le_card_submodules_finrank_two hd
  have hbound := (hsource.trans (Nat.add_le_add (Nat.mul_le_mul_left N hI) (Nat.mul_le_mul_left _ hI₀))).trans
    ((binary_plane_weight_comparison hp hC hgap).resolve_right (not_le_of_gt hCR))
  -- The marked model uses the final coordinate of the elementary binary projection.
  have hdiv : 2 ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := 2) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  let pr : T →* Multiplicative F₂ :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let χ := ψ.comp pr
  let α := (extensionFieldUnitAction F F (F × F)).comp χ
  let D := Multiplicative (F × F) ⋊[linearActionMulAut α] T
  have hT : Nat.card T = 2 ^ (b + 2) := by
    change Nat.card W₂ = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F₂), hW₂, ZMod.card]
  have hCe : C = Nat.card (Submodule F (F × F)) :=
    Nat.card_congr (Submodule.orderIsoMapComap (LinearEquiv.ofFinrankEq _ _
      (hd.trans (show Module.finrank F (F × F) = 2 by rw [Module.finrank_prod, Module.finrank_self]).symm) : Q ≃ₗ[F] (F × F))).toEquiv
  have hsize : Nat.card (Submodule F (F × F)) ≤ p ^ (2 * 1) + 1 + (p ^ 1 + 1) * p ^ 1 :=
    by simpa only [Nat.mul_one, pow_one, ← hCe] using hCR.le
  have hinactive := (card_inactive_binary_projections_le (A := W₁) ψ hψ).trans_eq (hSub W₁)
  have hsum : Nat.card {J : Subgroup T // χ.comp J.subtype = 1} +
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} = Nat.card (Subgroup T) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun J : Subgroup T => χ.comp J.subtype = 1))
  have hmark : Nat.card (Submodule F₂ W₂) - Nat.card (Submodule F₂ W₁) ≤
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} := by
    rw [hSub W₂] at hsum
    change Nat.card {J : Subgroup T // χ.comp J.subtype = 1} ≤ Nat.card (Submodule F₂ W₁) at hinactive
    omega
  have hmodel := scalar_plane_model_card_ge_of_active_projection_count hc hT (Module.finrank_self F) χ hsize
  dsimp only at hmodel
  simp only [Nat.mul_one, pow_one] at hmodel
  have hh := hbound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (R - C) hmark) _)
  rw [← hSub W₂, hCe] at hh
  have hcD := hh.trans hmodel
  let eu : ULift.{u} D ≃* D := MulEquiv.ulift
  refine ⟨ULift.{u} D, inferInstance, ?_, hcD.trans_eq (Nat.card_congr eu.mapSubgroup.toEquiv).symm⟩
  rw [Nat.card_congr eu.toEquiv]
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hT,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, hi, htop, finrank_top]
  have hQ' : Nat.card (F × F) = Nat.card Q := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := F), ZMod.card,
      Nat.card_eq_fintype_card (α := Q), Module.card_eq_pow_finrank (K := F), hd, ZMod.card, pow_two]
  exact congrArg (· * 2 ^ (b + 2)) (hQ'.trans hQ)

/-- A commuting irreducible image embeds in the units of its finite
endomorphism division ring, which is a field. -/
theorem isCyclic_range_of_commuting_irreducible_action {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Finite V] [Nontrivial V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V)
    (hcomm : ∀ g h, ρ g * ρ h = ρ h * ρ g)
    (hirr : ∀ U : Submodule F V, (∀ g, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤) :
    IsCyclic ρ.range := by
  classical
  let π : Representation F G V := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ
  let R := MonoidAlgebra F G
  let M := π.asModule
  let E := Module.End R M
  let : Nontrivial M := ‹Nontrivial V›
  let : Finite M := ‹Finite V›
  let : Module F M := π.instModuleAsModule
  let : IsScalarTower F (MonoidAlgebra F G) M := by
    change IsScalarTower F (MonoidAlgebra F G) π.asModule
    infer_instance
  let : IsSimpleModule R M := by
    rw [isSimpleModule_iff]
    refine { eq_bot_or_eq_top := fun U => ?_ }
    let P := Subrepresentation.ofSubmodule' (ρ := π) U
    have hh := hirr P.toSubmodule (fun g v hv => P.apply_mem_toSubmodule g hv)
    rcases hh with h | h
    · left
      apply bot_unique
      intro v hv
      have hh : v ∈ P.toSubmodule := hv
      rwa [h] at hh
    · right
      apply top_unique
      intro v _
      have ht (w : V) : w ∈ P.toSubmodule := h.symm ▸ (Submodule.mem_top : w ∈ (⊤ : Submodule F V))
      exact ht v
  let : Finite E := Finite.of_injective (fun f : E => (f : M → M)) DFunLike.coe_injective
  let : Field E := littleWedderburn E
  let f : ρ.range →* E :=
    { toFun := fun g => MonoidAlgebra.equivariantOfLinearOfComm (show M →ₗ[F] M from g.val.toLinearMap) (fun x v => by
        obtain ⟨y, hy⟩ := g.property
        rw [Representation.single_smul, Representation.single_smul, one_smul, one_smul]
        change g.val (ρ x v) = ρ x (g.val v)
        rw [← hy]
        exact DFunLike.congr_fun (hcomm y x) v)
      map_one' := by ext v; rfl
      map_mul' := by intro x y; ext v; rfl }
  let g : ρ.range →* Eˣ :=
    { toFun := fun x => ⟨f x, f x⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
        by rw [← map_mul, inv_mul_cancel, map_one]⟩
      map_one' := Units.ext (map_one f)
      map_mul' := fun x y => Units.ext (map_mul f x y) }
  apply isCyclic_of_injective g
  intro x y h
  have hh : f x = f y := congrArg Units.val h
  apply Subtype.ext
  ext v
  exact DFunLike.congr_fun hh (show M from v)

set_option maxHeartbeats 1300000 in
/-- For a noncommuting two-group image, the scalar preimage costs at
least two coordinates and the kernel costs at least three. -/
theorem binary_action_indices_of_noncommuting_range {G F V : Type*}
    [Group G] [Finite G] [Field F] [AddCommGroup V] [Module F V]
    (hG : IsPGroup 2 G) (ρ : G →* V ≃ₗ[F] V) (Y : Subgroup G)
    (hY : Y ≤ ρ.ker) {a : ℕ} (hi : Y.index = 2 ^ a)
    (hnc : ¬ IsMulCommutative ρ.range) :
    4 ≤ ((extensionFieldUnitAction F F V).range.comap ρ).index ∧ 3 ≤ a := by
  let H := ρ.range
  let χ := ρ.rangeRestrict
  let Z := (extensionFieldUnitAction F F V).range.comap H.subtype
  let S := (extensionFieldUnitAction F F V).range.comap ρ
  let : Finite H := Finite.of_surjective χ ρ.rangeRestrict_surjective
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hZ : Z ≤ Subgroup.center H := by
    intro z hz
    obtain ⟨c, hc⟩ := hz
    apply Subgroup.mem_center_iff.mpr
    intro g
    apply Subtype.ext
    ext v
    change g.val (z.val v) = z.val (g.val v)
    rw [← (show extensionFieldUnitAction F F V c = z.val from hc)]
    change g.val ((c : F) • v) = (c : F) • g.val v
    rw [map_smul]
  have hSZ : S = Z.comap χ := by ext g; rfl
  have hiS : S.index = Z.index := (congrArg Subgroup.index hSZ).trans
    (Z.index_comap_of_surjective (f := χ) ρ.rangeRestrict_surjective)
  have hH : IsPGroup 2 H := hG.of_surjective χ ρ.rangeRestrict_surjective
  obtain ⟨m, hm⟩ := hH.exists_card_eq
  have hcard := Subgroup.index_dvd_of_le hY
  rw [Subgroup.index_ker ρ, hi] at hcard
  change Nat.card H ∣ 2 ^ a at hcard
  have hm₀ : 3 ≤ m := by
    by_contra! h
    apply hnc
    have hh : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hh with h | h | h
    · have : IsCyclic H := isCyclic_of_card_dvd_prime (p := 2) (by rw [hm, h, pow_zero]; exact one_dvd _)
      exact IsCyclic.isMulCommutative
    · have : IsCyclic H := isCyclic_of_prime_card (p := 2) (by rw [hm, h, pow_one])
      exact IsCyclic.isMulCommutative
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (hm.trans (congrArg (2 ^ ·) h))
  have hzdiv : Z.index ∣ 2 ^ m := hm ▸ Z.index_dvd_card
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hzdiv
  refine ⟨?_, ?_⟩
  · rw [show ((extensionFieldUnitAction F F V).range.comap ρ).index = Z.index from hiS, hk]
    have hk₂ : 2 ≤ k := by
      by_contra! h
      apply hnc
      have hZd : Z.index ∣ 2 := by
        have he : k = 0 ∨ k = 1 := by omega
        rcases he with he | he <;> simp [hk, he]
      have hC : Nat.card (H ⧸ Subgroup.center H) ∣ 2 := by
        rw [← Subgroup.index_eq_card]
        exact (Subgroup.index_dvd_of_le hZ).trans hZd
      have : IsCyclic (H ⧸ Subgroup.center H) := isCyclic_of_card_dvd_prime (p := 2) hC
      exact isMulCommutative_of_isCyclic_quotient_center_self H
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk₂
  · rw [hm] at hcard
    exact hm₀.trans ((pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
      (Nat.le_of_dvd (by positivity) hcard))

/-- For an invariant coefficient plane the binary projection comparison
holds at the exact index in every bottom-action case. -/
theorem split_prime_power_total_comparison_two_of_invariant_binary {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 2) (hm : orderOf (p : ZMod 2) = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Nontrivial Q := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank F Q by rw [hd]; decide)
  by_cases hirr : ∀ U : Submodule F Q, (∀ g, ∀ v ∈ U, β g v ∈ U) → U = ⊥ ∨ U = ⊤
  swap
  · push Not at hirr
    obtain ⟨U, hU, hU₀, hU₁⟩ := hirr
    exact split_prime_power_total_comparison_two_of_invariant_reducible hG hc Y ρ L hL hi hd hm U hU₀ hU₁ hU
  by_cases hY : β.comp Y.subtype = 1
  swap
  · exact split_prime_power_total_comparison_two_of_irreducible_active_bottom hG hc Y ρ L hL hi hd hm hirr hY
  by_cases hcyc : IsCyclic β.range
  · exact split_prime_power_total_comparison_two_of_irreducible_cyclic_image hG hc Y ρ L hL hi hd hm hirr
  have hncomm : ¬ IsMulCommutative β.range := by
    intro h
    apply hcyc
    exact isCyclic_range_of_commuting_irreducible_action β
      (fun g k => congrArg Subtype.val (h.is_comm.comm (β.rangeRestrict g) (β.rangeRestrict k))) hirr
  have hYker : Y ≤ β.ker := fun g hg =>
    MonoidHom.mem_ker.mpr (DFunLike.congr_fun hY (⟨g, hg⟩ : Y))
  obtain ⟨hs, ha⟩ := binary_action_indices_of_noncommuting_range hG β Y hYker hi hncomm
  have hp : 3 ≤ p := by
    have hp₂ := (Fact.out : p.Prime).two_le
    by_contra! h
    have he : p = 2 := by omega
    subst p
    norm_num at hc
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  exact split_prime_power_total_comparison_two_of_scalar_preimage_index_ge_four hp hG hc Y ρ L hL
    hi (by omega) hd hm (hYker.trans (MonoidHom.ker_le_comap β _)) hs

/-- Relative dimension two with first active dimension one admits the
exact-index comparison through Sylow restriction. -/
theorem coprime_prime_power_total_comparison_two_of_one_dimensional_blocks
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 2)
    (hm : orderOf (p : ZMod q) = 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  by_cases hq : q = 2
  swap
  · exact coprime_prime_power_total_comparison_two_of_one_dimensional_blocks_odd S B hi hc hd hm hq
  subst q
  let P : Sylow 2 G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = 2 ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  by_cases hst : linearSubspaceStabilizer ρ L = ⊤
  swap
  · exact coprime_prime_power_total_comparison_two_of_one_dimensional_blocks_of_proper_stabilizer
      S B hi hc hd hm P hst
  have hLg (g : P) : ∀ v ∈ L, ρ g v ∈ L :=
    (show g ∈ linearSubspaceStabilizer ρ L from hst.symm ▸ Subgroup.mem_top g).1
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_two_of_invariant_binary P.isPGroup' hc Y ρ L hLg hy hd hm
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- All coprime prime-power intervals below three times the first active
dimension admit an exact-index total comparison. -/
theorem coprime_prime_power_total_comparison_below_third_active_dimension_all {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) < 3 * orderOf (p : ZMod q)) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  by_cases hm : 2 ≤ orderOf (p : ZMod q)
  · exact coprime_prime_power_total_comparison_below_third_active_dimension S B hi hc hd hm
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro hz
    exact ((Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm) ((ZMod.natCast_eq_zero_iff p q).mp hz)
  have hm₀ := (isUnit_iff_ne_zero.mpr hp0).isOfFinOrder.orderOf_pos
  have h₁ : orderOf (p : ZMod q) = 1 := by omega
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  by_cases hlow : Module.finrank (ZMod p) (V ⧸ L) < 2 * orderOf (p : ZMod q)
  · exact coprime_prime_power_total_comparison_below_twice_first_active_dimension S B hi hc hlow
  change Module.finrank (ZMod p) (V ⧸ L) < 3 * orderOf (p : ZMod q) at hd
  exact coprime_prime_power_total_comparison_two_of_one_dimensional_blocks S B hi hc
    (by change Module.finrank (ZMod p) (V ⧸ L) = 2; omega) h₁

/-- For three moving blocks, the one-block and two-block invariant
subspaces both satisfy the same projective-plane count. -/
theorem card_invariant_middle_ranks_le_three_block_averaging_kernel {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (hm : 0 < orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker =
      3 * orderOf (p : ZMod q)) :
    let m := orderOf (p : ZMod q)
    let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
    let I (k : ℕ) := {D : Submodule (ZMod p) V //
      D ≤ W ∧ Module.finrank (ZMod p) D = k ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
    let n := p ^ (2 * m) + p ^ m + 1
    Nat.card (I m) ≤ n ∧ Nat.card (I (2 * m)) ≤ n := by
  let F := ZMod p
  let m := orderOf (p : ZMod q)
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  let I (k : ℕ) := {D : Submodule F V //
    D ≤ W ∧ Module.finrank F D = k ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  let n := p ^ (2 * m) + p ^ m + 1
  have hp := (Fact.out : p.Prime).one_lt
  have hpos : 0 < p ^ m - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp hm.ne')
  have hcancel {c : ℕ} (h : c * (p ^ m - 1) ≤ p ^ (3 * m) - 1) : c ≤ n := by
    have hh : n * (p ^ m - 1) = p ^ (3 * m) - 1 := by
      dsimp [n]
      rw [Nat.mul_sub_left_distrib, mul_one, show 3 * m = 2 * m + m by omega, pow_add,
        add_mul, add_mul, one_mul, two_mul, pow_add]
      omega
    exact Nat.le_of_mul_le_mul_right (h.trans_eq hh.symm) hpos
  refine ⟨?_, ?_⟩
  · have h := card_mul_sub_one_le_of_disjoint_submodules W (fun x : I m => x.val)
      (fun x => x.property.1) (fun x => x.property.2.1) (fun x y h =>
        disjoint_of_ne_invariant_finrank_order_le_averaging_kernel hG ρ hr
          x.property.2.2 y.property.2.2 x.property.1 x.property.2.1 y.property.2.1
          (fun hxy => h (Subtype.ext hxy)))
    rw [show Module.finrank F W = 3 * m from hw] at h
    exact hcancel h
  · let Q := Module.Dual F W
    let : Finite Q := Finite.of_injective (fun t : Q => (t : W → F)) DFunLike.coe_injective
    let d (x : I (2 * m)) := x.val.comap W.subtype
    let f (x : I (2 * m)) : Submodule F Q := (d x).dualAnnihilator
    have hd (x : I (2 * m)) : Module.finrank F (d x) = 2 * m :=
      (Submodule.comapSubtypeEquivOfLe x.property.1).finrank_eq.trans x.property.2.1
    have hf (x : I (2 * m)) : Module.finrank F (f x) = m := by
      have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq (d x)
      change Module.finrank F (d x) + Module.finrank F (f x) = Module.finrank F W at hh
      rw [hd x, show Module.finrank F W = 3 * m from hw] at hh
      omega
    have hs (x y : I (2 * m)) (hne : x ≠ y) : x.val ⊔ y.val = W := by
      have hxy : Module.finrank F (x.val ⊓ y.val : Submodule F V) < 2 * m := by
        have hle := Submodule.finrank_mono (inf_le_left : x.val ⊓ y.val ≤ x.val)
        by_contra! h
        have he₁ := Submodule.eq_of_le_of_finrank_le (inf_le_left : x.val ⊓ y.val ≤ x.val)
          (by rw [x.property.2.1]; exact h)
        have he₂ := Submodule.eq_of_le_of_finrank_le (inf_le_right : x.val ⊓ y.val ≤ y.val)
          (by rw [y.property.2.1]; exact h)
        exact hne (Subtype.ext (he₁.symm.trans he₂))
      have hdiv := order_dvd_finrank_le_averaging_kernel hG ρ hr (x.val ⊓ y.val)
        (fun g v hv => ⟨x.property.2.2 g v hv.1, y.property.2.2 g v hv.2⟩)
        (inf_le_left.trans x.property.1)
      obtain ⟨t, ht⟩ := hdiv
      change Module.finrank F (x.val ⊓ y.val : Submodule F V) = m * t at ht
      have ht₁ : t ≤ 1 := by
        by_contra! h
        have hh := Nat.mul_le_mul_left m h
        rw [← ht, mul_comm m 2] at hh
        omega
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq x.val y.val
      rw [x.property.2.1, y.property.2.1] at hdim
      apply Submodule.eq_of_le_of_finrank_le (sup_le x.property.1 y.property.1)
      rw [show Module.finrank F W = 3 * m from hw]
      have hle := Nat.mul_le_mul_left m ht₁
      rw [← ht, mul_one] at hle
      omega
    have hdj (x y : I (2 * m)) (hne : x ≠ y) : Disjoint (f x) (f y) := by
      rw [disjoint_iff]
      change (d x).dualAnnihilator ⊓ (d y).dualAnnihilator = ⊥
      rw [← Submodule.dualAnnihilator_sup_eq]
      suffices hh : d x ⊔ d y = ⊤ by rw [hh, Submodule.dualAnnihilator_top]
      apply Submodule.map_injective_of_injective W.subtype_injective
      rw [Submodule.map_sup]
      change (x.val.comap W.subtype).map W.subtype ⊔ (y.val.comap W.subtype).map W.subtype = _
      rw [Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype,
        inf_eq_right.mpr x.property.1, inf_eq_right.mpr y.property.1, Submodule.map_top, Submodule.range_subtype, hs x y hne]
    have h := card_mul_sub_one_le_of_disjoint_submodules (⊤ : Submodule F Q) f (fun _ => le_top) hf hdj
    rw [finrank_top, Subspace.dual_finrank_eq, show Module.finrank F W = 3 * m from hw] at h
    exact hcancel h

open Classical in
set_option maxHeartbeats 1300000 in
/-- The three-block weight is bounded by the zero and whole weights
and the projective-plane counts for the two intermediate ranks. -/
theorem sum_three_block_weights_le {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) [Fintype (⊤ : Subgroup G)]
    (ρ : G →* V ≃ₗ[ZMod p] V) (hr : (Fintype.card (⊤ : Subgroup G) : ZMod p) ≠ 0)
    (hm : 0 < orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p) (subgroup_average (⊤ : Subgroup G) ρ).ker =
      3 * orderOf (p : ZMod q))
    [Fintype {D : Submodule (ZMod p) V //
      D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}] :
    let m := orderOf (p : ZMod q)
    ∑ D : {D : Submodule (ZMod p) V //
      D ≤ (subgroup_average (⊤ : Subgroup G) ρ).ker ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D},
      p ^ (3 * m - Module.finrank (ZMod p) D.val) ≤
      p ^ (3 * m) + 1 + (p ^ (2 * m) + p ^ m + 1) * (p ^ (2 * m) + p ^ m) := by
  classical
  let F := ZMod p
  let m := orderOf (p : ZMod q)
  let W := (subgroup_average (⊤ : Subgroup G) ρ).ker
  let I := {D : Submodule F V // D ≤ W ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  let J (k : ℕ) := {D : Submodule F V // D ≤ W ∧ Module.finrank F D = k ∧ ∀ g, ∀ v ∈ D, ρ g v ∈ D}
  let : Fintype (J m) := Fintype.ofFinite _
  let : Fintype (J (2 * m)) := Fintype.ofFinite _
  have hclasses (D : I) (hn₁ : Module.finrank F D.val ≠ m) (hn₂ : Module.finrank F D.val ≠ 2 * m) :
      D.val = ⊥ ∨ D.val = W := by
    obtain ⟨k, hk⟩ := order_dvd_finrank_le_averaging_kernel hG ρ hr D.val D.property.2 D.property.1
    have hle := Submodule.finrank_mono D.property.1
    change Module.finrank F D.val = m * k at hk
    change Module.finrank F D.val ≤ Module.finrank F W at hle
    change Module.finrank F W = 3 * m at hw
    have hk₃ : k ≤ 3 := by
      by_contra! h
      have hh := Nat.mul_lt_mul_of_pos_left h hm
      rw [← hk, mul_comm m 3, ← hw] at hh
      exact (not_le_of_gt hh) hle
    have hk₁ : k ≠ 1 := fun h => hn₁ (by rw [hk, h, mul_one])
    have hk₂ : k ≠ 2 := fun h => hn₂ (by rw [hk, h, mul_comm])
    have hh : k = 0 ∨ k = 3 := by omega
    rcases hh with h | h
    · exact Or.inl (Submodule.finrank_eq_zero.mp (by rw [hk, h, mul_zero]))
    · exact Or.inr (Submodule.eq_of_le_of_finrank_le D.property.1 (by rw [hk, h, hw, mul_comm]))
  have hm₂ : 2 * m ≠ m := by change 0 < m at hm; omega
  let f (D : I) : Bool ⊕ (J m ⊕ J (2 * m)) :=
    if h : Module.finrank F D.val = m then Sum.inr (Sum.inl ⟨D.val, D.property.1, h, D.property.2⟩)
    else if h : Module.finrank F D.val = 2 * m then Sum.inr (Sum.inr ⟨D.val, D.property.1, h, D.property.2⟩)
    else Sum.inl (decide (D.val = ⊥))
  have hf : Function.Injective f := by
    intro D E he
    have key (D : I) (hD₁ : Module.finrank F D.val ≠ m) (hD₂ : Module.finrank F D.val ≠ 2*m)
        (E : I) (hE₁ : Module.finrank F E.val ≠ m) (hE₂ : Module.finrank F E.val ≠ 2*m)
        (hh : decide (D.val = ⊥) = decide (E.val = ⊥)) : D = E := by
      have hiff := decide_eq_decide.mp hh
      apply Subtype.ext
      rcases hclasses D hD₁ hD₂ with h | h
      · exact h.trans (hiff.mp h).symm
      · rcases hclasses E hE₁ hE₂ with h' | h'
        · exact (hiff.mpr h').trans h'.symm
        · exact h.trans h'.symm
    by_cases hD₁ : Module.finrank F D.val = m <;> by_cases hE₁ : Module.finrank F E.val = m
    · simp only [f, dif_pos hD₁, dif_pos hE₁, Sum.inr.injEq, Sum.inl.injEq] at he
      exact Subtype.ext (congrArg (fun z : J m => z.val) he)
    · by_cases hE₂ : Module.finrank F E.val = 2 * m <;> simp [f, hD₁, hE₁, hE₂, hm₂] at he
    · by_cases hD₂ : Module.finrank F D.val = 2 * m <;> simp [f, hD₁, hE₁, hD₂, hm₂] at he
    · by_cases hD₂ : Module.finrank F D.val = 2 * m <;> by_cases hE₂ : Module.finrank F E.val = 2 * m
      · simp only [f, dif_neg hD₁, dif_neg hE₁, dif_pos hD₂, dif_pos hE₂, Sum.inr.injEq] at he
        exact Subtype.ext (congrArg (fun z : J (2*m) => z.val) he)
      · simp [f, hE₁, hD₂, hE₂, hm₂] at he
      · simp [f, hD₁, hD₂, hE₂, hm₂] at he
      · simp only [f, dif_neg hD₁, dif_neg hE₁, dif_neg hD₂, dif_neg hE₂, Sum.inl.injEq] at he
        exact key D hD₁ hD₂ E hE₁ hE₂ he
  let w : Bool ⊕ (J m ⊕ J (2 * m)) → ℕ :=
    Sum.elim (fun a => if a then p ^ (3 * m) else 1) (Sum.elim (fun _ => p ^ (2 * m)) (fun _ => p ^ m))
  have he (D : I) : p ^ (3 * m - Module.finrank F D.val) = w (f D) := by
    by_cases h₁ : Module.finrank F D.val = m
    · simp only [f, dif_pos h₁, w, Sum.elim_inr, Sum.elim_inl, h₁]
      congr 1
      omega
    by_cases h₂ : Module.finrank F D.val = 2 * m
    · simp only [f, dif_neg h₁, w, h₂]
      congr 1
      omega
    rcases hclasses D h₁ h₂ with hv | hv
    · have hdim : Module.finrank F D.val = 0 := Submodule.finrank_eq_zero.mpr hv
      have hh : f D = Sum.inl true := by
        simp only [f, dif_neg h₁, dif_neg h₂]
        exact congrArg Sum.inl (decide_eq_true hv)
      rw [hdim, Nat.sub_zero, hh]
      rfl
    · have hW : W ≠ ⊥ := by
        intro h
        have hh := congrArg (fun U : Submodule F V => Module.finrank F U) h
        change Module.finrank F W = _ at hw
        rw [hw, finrank_bot] at hh
        omega
      have hdim : Module.finrank F D.val = 3 * m :=
        (congrArg (fun U : Submodule F V => Module.finrank F U) hv).trans hw
      have hb : D.val ≠ ⊥ := hv.symm ▸ hW
      have hh : f D = Sum.inl false := by simp only [f, dif_neg h₁, dif_neg h₂, hb, decide_false]
      rw [hdim, Nat.sub_self, pow_zero, hh]
      rfl
  let n := p ^ (2 * m) + p ^ m + 1
  obtain ⟨h₁, h₂⟩ := card_invariant_middle_ranks_le_three_block_averaging_kernel hG ρ hr hm hw
  change Nat.card (J m) ≤ n at h₁
  change Nat.card (J (2 * m)) ≤ n at h₂
  change (∑ D : I, p ^ (3 * m - Module.finrank F D.val)) ≤ _
  calc
    _ = ∑ D : I, w (f D) := Finset.sum_congr rfl fun D _ => he D
    _ = ∑ z ∈ Finset.univ.image f, w z := (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ z, w z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = p ^ (3 * m) + 1 + (Nat.card (J m) * p ^ (2 * m) + Nat.card (J (2 * m)) * p ^ m) := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
      simp only [w, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, if_false,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, if_true, Nat.cast_id]
    _ ≤ p ^ (3 * m) + 1 + (n * p ^ (2 * m) + n * p ^ m) := Nat.add_le_add_left
      (Nat.add_le_add (Nat.mul_le_mul_right _ h₁) (Nat.mul_le_mul_right _ h₂)) _
    _ = _ := by rw [← Nat.mul_add]

/-- For block dimension two, the three-block weight fits among rank-three
graph subspaces in a six-dimensional moving space. -/
theorem order_two_three_block_weight_le_card_submodules {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = 6) :
    p ^ 6 + 1 + (p ^ 4 + p ^ 2 + 1) * (p ^ 4 + p ^ 2) ≤ Nat.card (Submodule (ZMod p) V) := by
  have hp := (Fact.out : p.Prime).two_le
  have hp₂ : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  have h₄ : 4 * p ^ 2 ≤ p ^ 4 := by
    rw [show 4 = 2 + 2 by decide, pow_add]
    exact Nat.mul_le_mul_right _ hp₂
  have h₆ : 4 * p ^ 4 ≤ p ^ 6 := by
    rw [show 6 = 2 + 4 by decide, pow_add]
    exact Nat.mul_le_mul_right _ hp₂
  have h₈ : 4 * p ^ 6 ≤ p ^ 8 := by
    rw [show 8 = 2 + 6 by decide, pow_add]
    exact Nat.mul_le_mul_right _ hp₂
  have hg := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := 3) (by rw [hd]; decide)
  rw [hd] at hg
  change p ^ 9 ≤ _ at hg
  calc
    _ = p ^ 8 + 3 * p ^ 6 + 2 * p ^ 4 + p ^ 2 + 1 := by ring
    _ ≤ 2 * p ^ 8 := by omega
    _ ≤ p ^ 9 := by rw [show 9 = 1 + 8 by decide, pow_add, pow_one]; exact Nat.mul_le_mul_right _ hp
    _ ≤ _ := hg.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- For block dimension at least two, graph subspaces in the
three-block moving space absorb its weighted count. -/
theorem three_block_weight_le_card_submodules {V : Type*}
    [AddCommGroup V] [Finite V] {p m : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hm : 2 ≤ m) (hd : Module.finrank (ZMod p) V = 3 * m) :
    p ^ (3 * m) + 1 + (p ^ (2 * m) + p ^ m + 1) * (p ^ (2 * m) + p ^ m) ≤
      Nat.card (Submodule (ZMod p) V) := by
  by_cases h : m = 2
  · subst m
    exact order_two_three_block_weight_le_card_submodules hd
  have hm₃ : 3 ≤ m := by omega
  have hp := (Fact.out : p.Prime).two_le
  have hp₀ : 0 < p := by omega
  have hgraph := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := m)
    (show m ≤ Module.finrank (ZMod p) V by rw [hd]; omega)
  rw [hd, show 3 * m - m = 2 * m by omega] at hgraph
  have hx : p ^ m ≤ p ^ (2 * m) := Nat.pow_le_pow_right hp₀ (by omega)
  have hy : 1 ≤ p ^ (2 * m) := Nat.one_le_pow _ _ hp₀
  have h₃ : p ^ (3 * m) ≤ p ^ (4 * m) := Nat.pow_le_pow_right hp₀ (by omega)
  have h₄ : 1 ≤ p ^ (4 * m) := Nat.one_le_pow _ _ hp₀
  have hmul :
      (p ^ (2 * m) + p ^ m + 1) * (p ^ (2 * m) + p ^ m) ≤ 6 * p ^ (4 * m) := by
    calc
      _ ≤ (3 * p ^ (2 * m)) * (2 * p ^ (2 * m)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by rw [show 4 * m = 2 * m + 2 * m by omega, pow_add]; ring
  have hh : 4 * m + 3 ≤ m * (2 * m) := by
    have h := Nat.mul_le_mul_right m hm₃
    nlinarith
  calc
    _ ≤ 8 * p ^ (4 * m) := by omega
    _ ≤ p ^ 3 * p ^ (4 * m) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp 3)
    _ = p ^ (4 * m + 3) := by rw [pow_add, mul_comm]
    _ ≤ p ^ (m * (2 * m)) := Nat.pow_le_pow_right hp₀ hh
    _ ≤ Nat.card (Submodule (ZMod p) V) :=
      hgraph.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- A three-block projection fiber is bounded by the fixed-space subspace
count times the weighted count of the moving summand. -/
theorem split_projection_coordinate_sum_le_of_three_moving_blocks {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (hm : 0 < orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        3 * orderOf (p : ZMod q)) :
    let m := orderOf (p : ZMod q)
    let A := linear_fixed_submodule ⊤ (saturatedProjectionAction ρ L J)
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤
      Nat.card (Submodule (ZMod p) A) *
        (p ^ (3 * m) + 1 + (p ^ (2 * m) + p ^ m + 1) * (p ^ (2 * m) + p ^ m)) := by
  let F := ZMod p
  let m := orderOf (p : ZMod q)
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let A := linear_fixed_submodule (⊤ : Subgroup J) τ
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let I := {D : Submodule F (V ⧸ M) // D ≤ W ∧ ∀ g, ∀ v ∈ D, τ g v ∈ D}
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype I := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hbounded : ∀ z' : SplitIntervalCoordinates Y ρ L, z'.val.1 = J →
      splitCoordinateMultiplicity Y ρ L z' ≤ p ^ (3 * m) := by
    rintro ⟨⟨J', D'⟩, hp⟩ he
    change J' = J at he
    subst J'
    have hh := splitCoordinateMultiplicity_le_saturated_moving_power hG hc Y ρ L
      (⟨(J, D'), hp⟩ : SplitIntervalCoordinates Y ρ L)
    change _ ≤ p ^ Module.finrank F W at hh
    rwa [hw] at hh
  have hs := split_projection_coordinate_sum_le_of_moving_weights hG hc Y ρ L J
    (3 * m) hw (p ^ (3 * m)) (fun z _ => hbounded z.val z.property)
  have he (D : I) : (if D.val = ⊥ then p ^ (3 * m) else p ^ (3 * m - Module.finrank F D.val)) =
      p ^ (3 * m - Module.finrank F D.val) := by
    by_cases h : D.val = ⊥
    · rw [if_pos h, show Module.finrank F D.val = 0 from Submodule.finrank_eq_zero.mpr h, Nat.sub_zero]
    · rw [if_neg h]
  change _ ≤ Nat.card (Submodule F A) * (∑ D : I,
    if D.val = ⊥ then p ^ (3 * m) else p ^ (3 * m - Module.finrank F D.val)) at hs
  rw [Finset.sum_congr rfl (fun D _ => he D)] at hs
  exact hs.trans (Nat.mul_le_mul_left _ (sum_three_block_weights_le (hG.to_subgroup J) τ hr hm hw))

/-- For block dimension at least two, a three-block projection fiber
fits within the full coefficient subspace count. -/
theorem split_projection_coordinate_sum_le_submodules_of_three_moving_blocks {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (hm : 2 ≤ orderOf (p : ZMod q))
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        3 * orderOf (p : ZMod q)) :
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤ Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hcard := three_block_weight_le_card_submodules (V := W) hm hw
  refine ((split_projection_coordinate_sum_le_of_three_moving_blocks hG hc Y ρ L J (by omega) hw).trans
    (Nat.mul_le_mul_left _ hcard)).trans ?_
  refine (card_submodule_mul_le_of_isCompl_of_bound
    (isCompl_fixed_averaging_kernel (⊤ : Subgroup J) τ hr) (le_refl (Nat.card (Submodule F W)))).trans ?_
  let f := L.mapQ M LinearMap.id (le_invariantSpan (ρ.comp J.subtype) L)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨v, rfl⟩ := M.mkQ_surjective x
    exact ⟨L.mkQ v, rfl⟩
  exact Nat.card_le_card_of_injective (Submodule.comap f) (Submodule.comap_injective_of_surjective hf)

/-- A new coefficient coordinate yields at least p extensions of every
proper hyperplane subspace and one extension of the whole hyperplane. -/
theorem card_submodule_prod_prime_field_growth {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] :
    (p + 1) * Nat.card (Submodule (ZMod p) V) + 1 ≤
      Nat.card (Submodule (ZMod p) (V × ZMod p)) + p := by
  classical
  let F := ZMod p
  let I := Submodule F V
  let : Fintype I := Fintype.ofFinite _
  have hb (U : I) : p + (if U = ⊤ then 1 else 0) ≤ Nat.card (V ⧸ U) + (if U = ⊤ then p else 0) := by
    let : Finite (V ⧸ U) := Finite.of_surjective U.mkQ U.mkQ_surjective
    let : Fintype (V ⧸ U) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    by_cases h : U = ⊤
    · rw [if_pos h, if_pos h]
      have hpos : 0 < p ^ Module.finrank F (V ⧸ U) := pow_pos (Fact.out : p.Prime).pos _
      omega
    · rw [if_neg h, if_neg h, add_zero, add_zero]
      have hh := U.finrank_quotient_add_finrank
      have hu := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)
      rw [finrank_top] at hu
      change Module.finrank F (V ⧸ U) + Module.finrank F U = Module.finrank F V at hh
      exact (pow_one p).symm.le.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
        (show 1 ≤ Module.finrank F (V ⧸ U) by omega))
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun U _ => hb U)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  have hz : (∑ U : I, if U = ⊤ then (1 : ℕ) else 0) = 1 :=
    Fintype.sum_ite_eq' (⊤ : I) (fun _ => 1)
  have ht : (∑ U : I, if U = ⊤ then p else 0) = p :=
    Fintype.sum_ite_eq' (⊤ : I) (fun _ => p)
  rw [hz, ht] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_id] at hs
  have h := card_submodule_prod_field_ge_coset_sum (F := F) (V := V)
  change Nat.card I + (∑ U : I, Nat.card (V ⧸ U)) ≤ _ at h
  change (p + 1) * Nat.card I + 1 ≤ Nat.card (Submodule F (V × F)) + p
  rw [Nat.add_mul, one_mul]
  rw [Nat.mul_comm (Nat.card I) p] at hs
  omega

/-- Once a coefficient space has at least p subspaces, two added
coordinates realize the one-block weight p squared plus one. -/
theorem card_submodule_mul_pow_two_add_one_le_prod_two {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : 2 ≤ Module.finrank (ZMod p) V) :
    Nat.card (Submodule (ZMod p) V) * (p ^ 2 + 1) ≤
      Nat.card (Submodule (ZMod p) ((V × ZMod p) × ZMod p)) := by
  let F := ZMod p
  let C₀ := Nat.card (Submodule F V)
  let C₁ := Nat.card (Submodule F (V × F))
  let C₂ := Nat.card (Submodule F ((V × F) × F))
  change 2 ≤ Module.finrank F V at hd
  have hp := (Fact.out : p.Prime).two_le
  have hbase : p ≤ C₀ := by
    have hh := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := 1) (show 1 ≤ Module.finrank F V by omega)
    rw [one_mul] at hh
    calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (Module.finrank F V - 1) :=
        Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
      _ ≤ _ := hh.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  have h₁ : (p + 1) * C₀ + 1 ≤ C₁ + p := card_submodule_prod_prime_field_growth (V := V)
  have h₂ : (p + 1) * C₁ + 1 ≤ C₂ + p := card_submodule_prod_prime_field_growth (V := V × F)
  rw [Nat.add_mul, one_mul] at h₁ h₂
  have h₄ : p * C₀ ≤ C₁ := by omega
  have h₅ : p ≤ C₁ := (Nat.le_mul_of_pos_right p (by omega : 0 < C₀)).trans h₄
  have h₆ : 2 * C₀ ≤ C₁ := (Nat.mul_le_mul_right C₀ hp).trans h₄
  have h₇ : p * C₁ + C₀ ≤ C₂ := by omega
  change C₀ * (p ^ 2 + 1) ≤ C₂
  rw [Nat.mul_add, mul_one, Nat.mul_comm C₀, pow_two, Nat.mul_assoc]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left p h₄) _).trans h₇

/-- Once a coefficient space has at least p subspaces, three added
coordinates realize the one-block weight p cubed plus one. -/
theorem card_submodule_mul_pow_three_add_one_le_prod_three {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : 2 ≤ Module.finrank (ZMod p) V) :
    Nat.card (Submodule (ZMod p) V) * (p ^ 3 + 1) ≤
      Nat.card (Submodule (ZMod p) (((V × ZMod p) × ZMod p) × ZMod p)) := by
  let F := ZMod p
  let C₀ := Nat.card (Submodule F V)
  let C₂ := Nat.card (Submodule F ((V × F) × F))
  let C₃ := Nat.card (Submodule F (((V × F) × F) × F))
  change 2 ≤ Module.finrank F V at hd
  have hbase : p ≤ C₀ := by
    have hh := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := 1) (show 1 ≤ Module.finrank F V by omega)
    rw [one_mul] at hh
    calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (Module.finrank F V - 1) :=
        Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
      _ ≤ _ := hh.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  have h₂ : C₀ * (p ^ 2 + 1) ≤ C₂ := card_submodule_mul_pow_two_add_one_le_prod_two hd
  rw [Nat.mul_add, mul_one] at h₂
  have h₃ : (p + 1) * C₂ + 1 ≤ C₃ + p := card_submodule_prod_prime_field_growth (V := (V × F) × F)
  rw [Nat.add_mul, one_mul] at h₃
  have h₄ : p * C₂ ≤ C₃ := by omega
  have h₅ := Nat.mul_le_mul_left p h₂
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm p C₀, Nat.mul_assoc, ← pow_succ'] at h₅
  have h₆ : C₀ ≤ p * C₀ := by
    simpa only [one_mul] using Nat.mul_le_mul_right C₀ (Fact.out : p.Prime).one_lt.le
  rw [Nat.mul_comm C₀ p] at h₅
  change C₀ * (p ^ 3 + 1) ≤ C₃
  rw [Nat.mul_add, mul_one]
  exact le_trans (Nat.add_le_add_left h₆ _) (h₅.trans h₄)

/-- For order two or three, one moving block fits the coefficient subspace
count once the ambient quotient reaches three block dimensions. -/
theorem split_one_block_projection_coordinate_sum_le_of_small_order_and_large_quotient {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (hd : 3 * orderOf (p : ZMod q) ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hm₂ : 2 ≤ orderOf (p : ZMod q)) (hm₃ : orderOf (p : ZMod q) ≤ 3)
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        orderOf (p : ZMod q)) :
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤ Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let A := linear_fixed_submodule (⊤ : Subgroup J) τ
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let Q := V ⧸ L
  let m := orderOf (p : ZMod q)
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  change 3 * m ≤ Module.finrank F Q at hd
  change 2 ≤ m at hm₂
  change m ≤ 3 at hm₃
  have hb := split_one_block_projection_coordinate_sum_le hG hc Y ρ L J (by omega) hw
  change _ ≤ Nat.card (Submodule F A) * (p ^ orderOf (p : ZMod q) + 1) at hb
  refine hb.trans ?_
  by_cases ha : 2 ≤ Module.finrank F A
  · let T := A × (Fin m → F)
    have hT : Module.finrank F T = Module.finrank F A + m := by
      change Module.finrank F (A × (Fin m → F)) = _
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hs : Nat.card (Submodule F A) * (p ^ m + 1) ≤ Nat.card (Submodule F T) := by
      rcases (show m = 2 ∨ m = 3 by omega) with h | h
      · let e : ((A × F) × F) ≃ₗ[F] T := LinearEquiv.ofFinrankEq _ _ (by
          rw [hT, h, Module.finrank_prod, Module.finrank_prod, Module.finrank_self])
        calc
          _ = Nat.card (Submodule F A) * (p ^ 2 + 1) := by rw [h]
          _ ≤ _ := (card_submodule_mul_pow_two_add_one_le_prod_two ha).trans_eq
            (Nat.card_congr (Submodule.orderIsoMapComap e).toEquiv)
      · let e : (((A × F) × F) × F) ≃ₗ[F] T := LinearEquiv.ofFinrankEq _ _ (by
          rw [hT, h, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self])
        calc
          _ = Nat.card (Submodule F A) * (p ^ 3 + 1) := by rw [h]
          _ ≤ _ := (card_submodule_mul_pow_three_add_one_le_prod_three ha).trans_eq
            (Nat.card_congr (Submodule.orderIsoMapComap e).toEquiv)
    have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
    have hAW : Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) :=
      Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
    let e : T ≃ₗ[F] (V ⧸ M) := LinearEquiv.ofFinrankEq _ _ (by rw [hT, ← hAW, hw])
    have hcount := Nat.card_congr (Submodule.orderIsoMapComap e).toEquiv
    let f := L.mapQ M LinearMap.id (le_invariantSpan (ρ.comp J.subtype) L)
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨v, rfl⟩ := M.mkQ_surjective x
      exact ⟨L.mkQ v, rfl⟩
    exact (hs.trans_eq hcount).trans
      (Nat.card_le_card_of_injective (Submodule.comap f) (Submodule.comap_injective_of_surjective hf))
  · have hsmall := card_submodule_le_two_of_finrank_le_one (p := p) (V := A) (show Module.finrank F A ≤ 1 by omega)
    have hg := prime_pow_mul_le_card_submodules_finrank (V := Q) (p := p) (k := 1) (show 1 ≤ Module.finrank F Q by omega)
    rw [one_mul] at hg
    have hp := (Fact.out : p.Prime).two_le
    have hp₀ : 0 < p := by omega
    calc
      _ ≤ 2 * (p ^ m + 1) := Nat.mul_le_mul_right _ hsmall
      _ ≤ 4 * p ^ m := by have := Nat.one_le_pow m p hp₀; omega
      _ ≤ p ^ 2 * p ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp 2)
      _ = p ^ (2 + m) := (pow_add p 2 m).symm
      _ ≤ p ^ (Module.finrank F Q - 1) := Nat.pow_le_pow_right hp₀ (by omega)
      _ ≤ _ := hg.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- For order three, one moving block fits the coefficient subspace count
in ambient dimension at least nine. -/
theorem split_one_block_projection_coordinate_sum_le_of_order_three_and_large_quotient {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (hd : 9 ≤ Module.finrank (ZMod p) (V ⧸ L)) (hm : orderOf (p : ZMod q) = 3)
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        orderOf (p : ZMod q)) :
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤ Nat.card (Submodule (ZMod p) (V ⧸ L)) :=
  split_one_block_projection_coordinate_sum_le_of_small_order_and_large_quotient hG hc Y ρ L J
    (by rw [hm]; exact hd) (by omega) hm.le hw

/-- In relative dimension six or seven, the remaining graph-subspace
capacity absorbs the two-block weight of order two. -/
theorem order_two_two_block_weight_with_padding_le_card_submodules {A V : Type*}
    [AddCommGroup A] [Finite A] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) V]
    (hd₆ : 6 ≤ Module.finrank (ZMod p) V) (hd₈ : Module.finrank (ZMod p) V < 8)
    (hA : Module.finrank (ZMod p) A + 4 ≤ Module.finrank (ZMod p) V) :
    Nat.card (Submodule (ZMod p) A) * (p ^ 4 + 1 + (p ^ 2 + 1) * p ^ 2) ≤
      Nat.card (Submodule (ZMod p) V) := by
  let F := ZMod p
  let d := Module.finrank F V
  change 6 ≤ d at hd₆
  change d < 8 at hd₈
  change Module.finrank F A + 4 ≤ d at hA
  have hp := (Fact.out : p.Prime).two_le
  have hp₂ : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  have hh : 4 * p ^ 2 ≤ p ^ 4 := by
    rw [show 4 = 2 + 2 by decide, pow_add]
    exact Nat.mul_le_mul_right _ hp₂
  have hw : p ^ 4 + 1 + (p ^ 2 + 1) * p ^ 2 ≤ 3 * p ^ 4 := by
    rw [add_mul, one_mul, ← pow_add]
    change p ^ 4 + 1 + (p ^ 4 + p ^ 2) ≤ _
    omega
  have hg := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := 3)
    (show 3 ≤ d by omega)
  change p ^ (3 * (d - 3)) ≤ _ at hg
  have hgraph := hg.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  rcases (show d = 6 ∨ d = 7 by omega) with h | h
  · have hsmall : Nat.card (Submodule F A) ≤ 2 * p ^ 2 := by
      have h := card_submodule_le_pow_add_one_of_finrank_le_two (p := p) (V := A)
        (show Module.finrank F A ≤ 2 by omega)
      exact h.trans ((Nat.add_le_add_right
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show Module.finrank F A ≤ 2 by omega)) 1).trans
        (by omega))
    rw [h] at hgraph
    change p ^ 9 ≤ _ at hgraph
    calc
      _ ≤ (2 * p ^ 2) * (3 * p ^ 4) := Nat.mul_le_mul hsmall hw
      _ = 6 * p ^ 6 := by ring
      _ ≤ p ^ 9 := by
        rw [show 9 = 3 + 6 by decide, pow_add]
        exact Nat.mul_le_mul_right _ ((by decide : 6 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hp 3))
      _ ≤ _ := hgraph
  · have hsmall : Nat.card (Submodule F A) ≤ 4 * p ^ 3 := by
      let r := Module.finrank F A
      have hr : r ≤ 3 := by dsimp [r]; omega
      have h := card_submodule_le_rank_count_mul_pow (V := A) (p := p)
      change Nat.card (Submodule F A) ≤ (r + 1) * p ^ (r * (r / 2)) at h
      exact h.trans (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos ((Nat.mul_le_mul hr (Nat.div_le_div_right hr)).trans (by decide))))
    rw [h] at hgraph
    change p ^ 12 ≤ _ at hgraph
    calc
      _ ≤ (4 * p ^ 3) * (3 * p ^ 4) := Nat.mul_le_mul hsmall hw
      _ = 12 * p ^ 7 := by ring
      _ ≤ p ^ 12 := by
        rw [show 12 = 5 + 7 by decide, pow_add]
        exact Nat.mul_le_mul_right _ ((by decide : 12 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left hp 5))
      _ ≤ _ := hgraph

/-- Two moving order-two blocks fit the central weight in the third
active range. -/
theorem split_projection_coordinate_sum_le_of_two_moving_order_two_blocks_in_third_range {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (hd₆ : 6 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hd₈ : Module.finrank (ZMod p) (V ⧸ L) < 8)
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
  have hA := he.trans_le (finrank_quotient_le_of_le (le_invariantSpan (ρ.comp J.subtype) L))
  have hs := split_projection_coordinate_sum_le_of_two_moving_blocks hG hc Y ρ L J (by omega) hw
  change _ ≤ Nat.card (Submodule F A) * (p ^ (2 * orderOf (p : ZMod q)) + 1 +
    (p ^ orderOf (p : ZMod q) + 1) * p ^ orderOf (p : ZMod q)) at hs
  rw [hm] at hs
  exact hs.trans (order_two_two_block_weight_with_padding_le_card_submodules hd₆ hd₈ hA)

/-- In the third active range with block dimension at least two, every
projection fits in the central subspace count. -/
theorem split_projection_fiber_card_le_below_fourth_active_dimension {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) < 4 * orderOf (p : ZMod q))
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
  have hw := (Submodule.finrank_le (R := F) W).trans
    (finrank_quotient_le_of_le (le_invariantSpan (ρ.comp J.subtype) L))
  have hk₃ : k ≤ 3 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left m (show 4 ≤ k by omega)
    rw [← hk, Nat.mul_comm m 4] at hh
    exact (not_le_of_gt hd) (hh.trans hw)
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with h | h | h | h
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
        hG hc Y ρ L J hd₃ hm (by omega) hW
    refine split_one_block_projection_coordinate_sum_le_of_capacity hG hc Y ρ L J (by omega) hW (Or.inl ?_)
    have he : Module.finrank F (Fin m → F) = m := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hh := prime_pow_finrank_add_one_le_card_submodules (V := Fin m → F)
      (show 4 ≤ Module.finrank F (Fin m → F) by rwa [he])
    rwa [he] at hh
  · have hW : Module.finrank F W = 2 * m := by rw [hk, h, Nat.mul_comm]
    by_cases h₂ : orderOf (p : ZMod q) = 2
    · exact split_projection_coordinate_sum_le_of_two_moving_order_two_blocks_in_third_range
        hG hc Y ρ L J (by rw [h₂] at hd₃; exact hd₃) (by rw [h₂] at hd; exact hd) h₂ hW
    · exact split_projection_coordinate_sum_le_submodules_of_two_moving_blocks hG hc Y ρ L J (by omega) hW
  · have hW : Module.finrank F W = 3 * m := by rw [hk, h, Nat.mul_comm]
    exact split_projection_coordinate_sum_le_submodules_of_three_moving_blocks hG hc Y ρ L J (by omega) hW

/-- The comparison below the fourth active dimension lifts through Sylow
restriction for block dimension at least two. -/
theorem coprime_prime_power_total_comparison_below_fourth_active_dimension_of_large_blocks {G E V : Type u}
    [Group G] [Finite G] [Group E] [Finite E] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) < 4 * orderOf (p : ZMod q))
    (hm : 2 ≤ orderOf (p : ZMod q)) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let P : Sylow q G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  change Module.finrank (ZMod p) (V ⧸ L) < _ at hd
  by_cases hlt : Module.finrank (ZMod p) (V ⧸ L) < 3 * orderOf (p : ZMod q)
  · exact coprime_prime_power_total_comparison_below_third_active_dimension_all S B hi hc hlt
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨hcard, hcount⟩ := split_prime_power_total_comparison_of_projection_bounds
    Y ρ L hL hy
    (split_projection_fiber_card_le_below_fourth_active_dimension P.isPGroup' hc Y ρ L hL hy hd (Nat.le_of_not_gt hlt) hm)
  exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance,
    hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- A coefficient space of dimension at most two has at most the field
size plus three subspaces. -/
theorem card_submodule_le_prime_add_three_of_finrank_le_two {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V ≤ 2) :
    Nat.card (Submodule (ZMod p) V) ≤ p + 3 := by
  classical
  let F := ZMod p
  let I := {U : Submodule F V // Module.finrank F U = 1}
  have hp := (Fact.out : p.Prime).one_lt
  have hline : Nat.card I ≤ p + 1 := by
    have hh := card_mul_sub_one_le_of_disjoint_submodules (⊤ : Submodule F V)
      (fun z : I => z.val) (fun _ => le_top) (fun x => x.property) (fun x y h => by
        rw [disjoint_iff]
        by_contra hn
        have hpos : 0 < Module.finrank F (x.val ⊓ y.val : Submodule F V) :=
          Nat.pos_iff_ne_zero.mpr (fun hz => hn (Submodule.finrank_eq_zero.mp hz))
        have hx := Submodule.eq_of_le_of_finrank_le (inf_le_left : x.val ⊓ y.val ≤ x.val)
          (by rw [x.property]; exact hpos)
        have hy := Submodule.eq_of_le_of_finrank_le (inf_le_right : x.val ⊓ y.val ≤ y.val)
          (by rw [y.property]; exact hpos)
        exact h (Subtype.ext (hx.symm.trans hy)))
    rw [finrank_top, pow_one] at hh
    have hpow : p ^ Module.finrank F V - 1 ≤ p ^ 2 - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hd) 1
    have he : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      rw [pow_two, Nat.mul_sub_left_distrib, add_mul, one_mul, mul_one]
      omega
    exact Nat.le_of_mul_le_mul_right ((hh.trans hpow).trans_eq he) (by omega)
  let f (U : Submodule F V) : I ⊕ Bool :=
    if h : Module.finrank F U = 1 then Sum.inl ⟨U, h⟩ else Sum.inr (decide (U = ⊥))
  have hclasses (U : Submodule F V) (h : Module.finrank F U ≠ 1) : U = ⊥ ∨ U = ⊤ := by
    have hle : Module.finrank F U ≤ Module.finrank F V := Submodule.finrank_le U
    change Module.finrank F V ≤ 2 at hd
    by_cases hz : Module.finrank F U = 0
    · exact Or.inl (Submodule.finrank_eq_zero.mp hz)
    · exact Or.inr (Submodule.eq_top_of_finrank_eq (by omega))
  have hf : Function.Injective f := by
    intro U W he
    by_cases hU : Module.finrank F U = 1 <;> by_cases hW : Module.finrank F W = 1
    · simp only [f, dif_pos hU, dif_pos hW, Sum.inl.injEq] at he
      exact congrArg (fun z : I => z.val) he
    · simp [f, hU, hW] at he
    · simp [f, hU, hW] at he
    · simp only [f, dif_neg hU, dif_neg hW, Sum.inr.injEq] at he
      have hh := decide_eq_decide.mp he
      rcases hclasses U hU with h | h
      · exact h.trans (hh.mp h).symm
      · rcases hclasses W hW with h' | h'
        · exact (hh.mpr h').trans h'.symm
        · exact h.trans h'.symm
  have hh := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hh
  change Nat.card (Submodule F V) ≤ p + 3
  omega

/-- In dimension at least two, adjoining one coordinate realizes the one-line weight. -/
theorem card_submodule_mul_prime_add_one_le_prod_field {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : 2 ≤ Module.finrank (ZMod p) V) :
    Nat.card (Submodule (ZMod p) V) * (p + 1) ≤
      Nat.card (Submodule (ZMod p) (V × ZMod p)) := by
  classical
  let F := ZMod p
  let I := Submodule F V
  let : Fintype I := Fintype.ofFinite _
  have hp := (Fact.out : p.Prime).two_le
  have hb (U : I) : p + (if U = ⊥ then p else 0) ≤
      Nat.card (V ⧸ U) + (if U = ⊤ then p else 0) := by
    let : Finite (V ⧸ U) := Finite.of_surjective U.mkQ U.mkQ_surjective
    let : Fintype (V ⧸ U) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    have hdim := U.finrank_quotient_add_finrank
    change Module.finrank F (V ⧸ U) + Module.finrank F U = Module.finrank F V at hdim
    change 2 ≤ Module.finrank F V at hd
    by_cases hz : U = ⊥
    · have hrank : Module.finrank F U = 0 := Submodule.finrank_eq_zero.mpr hz
      have hpow := Nat.pow_le_pow_right (Fact.out : p.Prime).pos
        (show 2 ≤ Module.finrank F (V ⧸ U) by omega)
      have hh : p + p ≤ p ^ 2 := by nlinarith
      rw [if_pos hz]
      exact hh.trans (hpow.trans (Nat.le_add_right _ _))
    rw [if_neg hz, add_zero]
    by_cases ht : U = ⊤
    · rw [if_pos ht]
      exact Nat.le_add_left _ _
    rw [if_neg ht, add_zero]
    have hu := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
    rw [finrank_top] at hu
    exact (pow_one p).symm.le.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (show 1 ≤ Module.finrank F (V ⧸ U) by omega))
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun U _ => hb U)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Fintype.sum_ite_eq' (⊥ : I) (fun _ => p),
    Fintype.sum_ite_eq' (⊤ : I) (fun _ => p)] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_id] at hs
  have h := card_submodule_prod_field_ge_coset_sum (F := F) (V := V)
  change Nat.card I + (∑ U : I, Nat.card (V ⧸ U)) ≤ _ at h
  change Nat.card I * (p + 1) ≤ Nat.card (Submodule F (V × F))
  rw [Nat.mul_add, mul_one]
  omega

/-- A single moving line fits the central coefficient count in relative dimension at least three. -/
theorem split_projection_coordinate_sum_le_of_one_moving_line {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hd : 3 ≤ Module.finrank (ZMod p) (V ⧸ L)) (hm : orderOf (p : ZMod q) = 1)
    (J : Subgroup G) [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (hW : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker = 1) :
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule (⊤ : Subgroup J) τ
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hc' := isCompl_fixed_averaging_kernel (⊤ : Subgroup J) τ hr
  change IsCompl A W at hc'
  change 3 ≤ Module.finrank F (V ⧸ L) at hd
  have hs := split_one_block_projection_coordinate_sum_le hG hc Y ρ L J
    (by omega) (hW.trans hm.symm)
  change _ ≤ Nat.card (Submodule F A) * (p ^ orderOf (p : ZMod q) + 1) at hs
  rw [hm, pow_one] at hs
  refine hs.trans ?_
  by_cases ha : 2 ≤ Module.finrank F A
  · have hWF : Module.finrank F W = Module.finrank F F := hW.trans (Module.finrank_self F).symm
    let eW : W ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ hWF
    let e :=
      ((LinearEquiv.refl F A).prodCongr eW.symm).trans (A.prodEquivOfIsCompl W hc')
    have hcard := card_submodule_mul_prime_add_one_le_prod_field (V := A) (p := p) ha
    change _ ≤ Nat.card (Submodule F (A × F)) at hcard
    have htransport : Nat.card (Submodule F (A × F)) = Nat.card (Submodule F (V ⧸ M)) :=
      Nat.card_congr (Submodule.orderIsoMapComap e).toEquiv
    rw [htransport] at hcard
    let f := L.mapQ M LinearMap.id (le_invariantSpan (ρ.comp J.subtype) L)
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨v, rfl⟩ := M.mkQ_surjective x
      exact ⟨L.mkQ v, rfl⟩
    exact hcard.trans (Nat.card_le_card_of_injective (Submodule.comap f)
      (Submodule.comap_injective_of_surjective hf))
  · have hA := card_submodule_le_two_of_finrank_le_one (V := A) (show Module.finrank F A ≤ 1 by omega)
    have hg := prime_pow_mul_le_card_submodules_finrank (V := V ⧸ L) (p := p) (k := 1) (show 1 ≤ Module.finrank F (V ⧸ L) by omega)
    rw [one_mul] at hg
    have hg' := (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (show 2 ≤ Module.finrank F (V ⧸ L) - 1 by omega)).trans hg
    have hcap := (Nat.add_le_add_right hg' 2).trans
      (card_submodules_finrank_add_two_le (by decide : 0 < 1)
        (show 1 < Module.finrank F (V ⧸ L) by omega))
    exact (Nat.mul_le_mul_right _ hA).trans
      ((by nlinarith [(Fact.out : p.Prime).two_le] : 2 * (p + 1) ≤ p ^ 2 + 2).trans hcap)

/-- At first active dimension one and relative dimension three, a
single moving block is absorbed by the central coefficient count. -/
theorem split_projection_coordinate_sum_le_of_one_moving_line_in_three {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V) (J : Subgroup G)
    [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod q) = 1)
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker =
        orderOf (p : ZMod q)) :
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤ Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  exact split_projection_coordinate_sum_le_of_one_moving_line hG hc Y ρ L hd.ge hm J (hw.trans hm)

set_option maxHeartbeats 1300000 in
/-- A nontrivial scalar projection on a three-dimensional coefficient
space realizes the weighted projective-plane count. -/
theorem scalar_three_space_active_projection_coordinate_sum_ge {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = 3)
    (χ : G →* (ZMod p)ˣ) (J : Subgroup G) (hJ : χ.comp J.subtype ≠ 1)
    [Fintype {z : SplitIntervalCoordinates ⊥ ((extensionFieldUnitAction (ZMod p) (ZMod p) V).comp χ) ⊥ //
      z.val.1 = J}] :
    p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p) ≤
      ∑ z : {z : SplitIntervalCoordinates ⊥ ((extensionFieldUnitAction (ZMod p) (ZMod p) V).comp χ) ⊥ //
        z.val.1 = J},
        splitCoordinateMultiplicity ⊥ ((extensionFieldUnitAction (ZMod p) (ZMod p) V).comp χ) ⊥ z.val := by
  classical
  let F := ZMod p
  let ρ := (extensionFieldUnitAction F F V).comp χ
  let T := {z : SplitIntervalCoordinates ⊥ ρ ⊥ // z.val.1 = J}
  let R (k : ℕ) := {U : Submodule F V // Module.finrank F U = k}
  let I := Bool ⊕ (R 1 ⊕ R 2)
  let : Fintype (R 1) := Fintype.ofFinite _
  let : Fintype (R 2) := Fintype.ofFinite _
  let D (x : I) : Submodule F V := x.elim (fun b => if b then ⊥ else ⊤)
    (Sum.elim Subtype.val Subtype.val)
  let r (x : I) : ℕ := x.elim (fun b => if b then 0 else 3) (Sum.elim (fun _ => 1) (fun _ => 2))
  have hr (x : I) : Module.finrank F (D x) = r x := by
    rcases x with b | ⟨x | x⟩
    · cases b
      · change Module.finrank F (⊤ : Submodule F V) = 3
        rw [finrank_top, hd]
      · exact finrank_bot F V
    · exact x.property
    · exact x.property
  have hD : Function.Injective D := by
    intro x y heq
    have hh := congrArg (fun U : Submodule F V => Module.finrank F U) heq
    rw [hr, hr] at hh
    rcases x with b | ⟨x | x⟩ <;> rcases y with b' | ⟨y | y⟩
    · cases b <;> cases b' <;> simp_all [r]
    · cases b <;> simp [r] at hh
    · cases b <;> simp [r] at hh
    · cases b' <;> simp [r] at hh
    · exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext heq))
    · simp [r] at hh
    · cases b' <;> simp [r] at hh
    · simp [r] at hh
    · exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext heq))
  let f (x : I) : T := ⟨scalarModelCoordinate (p := p) χ J (D x), rfl⟩
  have hfi : Function.Injective f := by
    intro x y hh
    apply hD
    exact Submodule.restrictScalars_injective F F V (congrArg (fun z : T => z.val.val.2) hh)
  have he (x : I) : splitCoordinateMultiplicity ⊥ ρ ⊥ (f x).val = p ^ (3 - r x) := by
    change splitCoordinateMultiplicity ⊥ ρ ⊥ (scalarModelCoordinate χ J (D x)) = _
    rw [scalarModelCoordinate_multiplicity_of_active χ J (D x) hJ, Submodule.restrictScalars_self]
    let : Finite (V ⧸ D x) := Finite.of_surjective (D x).mkQ (D x).mkQ_surjective
    let : Fintype (V ⧸ D x) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := (D x).finrank_quotient_add_finrank
    change Module.finrank F (V ⧸ D x) + Module.finrank F (D x) = Module.finrank F V at hh
    rw [hr x, hd] at hh
    omega
  obtain ⟨h₁, h₂⟩ := projective_plane_le_card_lines_and_planes_finrank_three hd
  change p ^ 2 + p + 1 ≤ Nat.card (R 1) at h₁
  change p ^ 2 + p + 1 ≤ Nat.card (R 2) at h₂
  calc
    _ ≤ p ^ 3 + 1 + (Nat.card (R 1) * p ^ 2 + Nat.card (R 2) * p) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right _ h₁) (Nat.mul_le_mul_right _ h₂)) _
    _ = ∑ x : I, p ^ (3 - r x) := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type]
      simp only [r, Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true, if_false, Nat.sub_zero,
        Nat.sub_self, pow_zero, show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide, pow_one,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_id]
    _ = ∑ x : I, splitCoordinateMultiplicity ⊥ ρ ⊥ (f x).val :=
      Finset.sum_congr rfl fun x _ => (he x).symm
    _ = ∑ z ∈ Finset.univ.image f, splitCoordinateMultiplicity ⊥ ρ ⊥ z.val :=
      by rw [Finset.sum_image hfi.injOn]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The scalar three-space model realizes the central count on each
inactive projection and the weighted projective-plane count on active ones. -/
theorem scalar_three_space_model_card_ge_of_active_projection_count {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (hi : Nat.card G = q ^ a)
    (hd : Module.finrank (ZMod p) V = 3) (χ : G →* (ZMod p)ˣ)
    (hsize : Nat.card (Submodule (ZMod p) V) ≤ p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)) :
    let C₀ := Nat.card (Submodule (ZMod p) V)
    let ρ := (extensionFieldUnitAction (ZMod p) (ZMod p) V).comp χ
    C₀ * Nat.card (Subgroup G) + (p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p) - C₀) *
      Nat.card {J : Subgroup G // χ.comp J.subtype ≠ 1} ≤
        Nat.card (Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) := by
  refine split_model_card_ge_of_marked_projection_bounds hc hi _ (fun J => χ.comp J.subtype ≠ 1)
    hsize ?_ (fun J h _ => scalar_three_space_active_projection_coordinate_sum_ge hd χ J h)
  intro J h
  have he := not_not.mp h
  apply MonoidHom.ext
  intro g
  change extensionFieldUnitAction (ZMod p) (ZMod p) V (χ g.val) = 1
  have hg : χ g.val = 1 := DFunLike.congr_fun he g
  rw [hg, map_one]

open Classical in
set_option maxHeartbeats 1300000 in
/-- In relative dimension three at order one, projections outside the
bottom stabilizer fit the central count. The fixed rank also bounds
the number of moving lines and their weight. -/
theorem split_projection_fiber_bounds_by_fixed_rank_in_three {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod q) = 1)
    (J : Subgroup G) [Fintype (⊤ : Subgroup J)] :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
    let R := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
    let n := Module.finrank (ZMod p) (linear_fixed_submodule (⊤ : Subgroup J)
      (saturatedProjectionAction ρ L J))
    let S := Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J}
    S ≤ (if J ≤ linearSubspaceStabilizer ρ L then max C R else C) ∧
      (1 ≤ n → S ≤ max C (2 * (p ^ 2 + 1 + (p + 1) * p))) ∧ (2 ≤ n → S ≤ C) := by
  let F := ZMod p
  let Q := V ⧸ L
  let C := Nat.card (Submodule F Q)
  let R := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
  let R₂ := p ^ 2 + 1 + (p + 1) * p
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule ⊤ τ
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  have hl : L ≤ M := le_invariantSpan σ L
  have hdim := finrank_quotient_le_of_le hl
  change Module.finrank F (V ⧸ M) ≤ Module.finrank F Q at hdim
  change Module.finrank F Q = 3 at hd
  have hw : Module.finrank F W ≤ Module.finrank F (V ⧸ M) := Submodule.finrank_le W
  have hs (h : ¬ J ≤ linearSubspaceStabilizer ρ L) : Module.finrank F (V ⧸ M) ≤ 2 := by
    have hne : L ≠ M := by
      intro he
      apply h
      intro g hg
      have hh (g : J) : ∀ v ∈ L, ρ g.val v ∈ L :=
        fun v hv => he.symm ▸ invariantSpan_invariant σ L g v (hl hv)
      exact ⟨hh ⟨g, hg⟩, hh ⟨g⁻¹, J.inv_mem hg⟩⟩
    have hlt : Module.finrank F L < Module.finrank F M :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl hne)
    have hLq := L.finrank_quotient_add_finrank
    have hMq := M.finrank_quotient_add_finrank
    change Module.finrank F Q + Module.finrank F L = Module.finrank F V at hLq
    change Module.finrank F (V ⧸ M) + Module.finrank F M = Module.finrank F V at hMq
    omega
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  obtain ⟨k, hk⟩ := order_dvd_finrank_averaging_kernel (hG.to_subgroup J) τ hr
  change Module.finrank F W = orderOf (p : ZMod q) * k at hk
  rw [hm, one_mul] at hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have hf := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
  change Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) at hf
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
  have hbase : C ≤ (if J ≤ linearSubspaceStabilizer ρ L then max C R else C) :=
    by split <;> first | exact le_max_left _ _ | rfl
  rcases hcases with h | h | h | h
  · have hW : W = ⊥ := Submodule.finrank_eq_zero.mp (hk.trans h)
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
    have hb := split_inactive_projection_coordinate_sum_le Y ρ L J hτ
    exact ⟨hb.trans hbase, fun _ => hb.trans (le_max_left _ _), fun _ => hb⟩
  · have hb := split_projection_coordinate_sum_le_of_one_moving_line_in_three hG hc Y ρ L J hd hm
      ((hk.trans h).trans hm.symm)
    exact ⟨hb.trans hbase, fun _ => hb.trans (le_max_left _ _), fun _ => hb⟩
  · have h₂ := split_projection_coordinate_sum_le_of_two_moving_blocks hG hc Y ρ L J (by omega)
      (show Module.finrank F W = 2 * orderOf (p : ZMod q) by rw [hm]; omega)
    change _ ≤ Nat.card (Submodule F A) *
      (p ^ (2 * orderOf (p : ZMod q)) + 1 + (p ^ orderOf (p : ZMod q) + 1) * p ^ orderOf (p : ZMod q)) at h₂
    rw [hm, pow_one, Nat.mul_one] at h₂
    change _ ≤ Nat.card (Submodule F A) * R₂ at h₂
    have hA₁ : Module.finrank F A ≤ 1 := by omega
    have hc₂ := h₂.trans (Nat.mul_le_mul_right _ (card_submodule_le_two_of_finrank_le_one hA₁))
    refine ⟨?_, fun _ => hc₂.trans (le_max_right _ _), fun hn => ?_⟩
    swap
    · change 2 ≤ Module.finrank F A at hn
      omega
    refine h₂.trans ?_
    by_cases hJ : J ≤ linearSubspaceStabilizer ρ L
    · rw [if_pos hJ]
      have hA : Module.finrank F A ≤ 1 := by omega
      refine ((Nat.mul_le_mul_right _ (card_submodule_le_two_of_finrank_le_one hA)).trans ?_).trans
        (le_max_right C R)
      have hp := (Fact.out : p.Prime).two_le
      have hp₂ := Nat.pow_le_pow_left hp 2
      have hp₃ : p ^ 3 ≥ 2 * p ^ 2 := by
        rw [show 3 = 1 + 2 by decide, pow_add, pow_one]
        exact Nat.mul_le_mul_right _ hp
      dsimp [R₂, R]
      nlinarith
    · rw [if_neg hJ]
      have hA : Module.finrank F A = 0 := by have := hs hJ; omega
      have hcard := card_submodule_le_rank_count_mul_pow (V := A) (p := p)
      change Nat.card (Submodule F A) ≤ (Module.finrank F A + 1) *
        p ^ (Module.finrank F A * (Module.finrank F A / 2)) at hcard
      rw [hA] at hcard
      refine (Nat.mul_le_mul_right _ (show Nat.card (Submodule F A) ≤ 1 from hcard)).trans ?_
      rw [one_mul]
      exact (show R₂ ≤ 2 * (p ^ 2 + p + 1) + 2 by dsimp [R₂]; nlinarith).trans
        (twice_projective_plane_add_two_le_card_submodules_finrank_three hd)
  · have hJ : J ≤ linearSubspaceStabilizer ρ L := by
      by_contra hn
      have := hs hn
      omega
    refine ⟨?_, fun hn => ?_, fun hn => ?_⟩
    rotate_left
    · change 1 ≤ Module.finrank F A at hn
      omega
    · change 2 ≤ Module.finrank F A at hn
      omega
    rw [if_pos hJ]
    have hA : Module.finrank F A = 0 := by omega
    have hcard := card_submodule_le_rank_count_mul_pow (V := A) (p := p)
    change Nat.card (Submodule F A) ≤ (Module.finrank F A + 1) *
      p ^ (Module.finrank F A * (Module.finrank F A / 2)) at hcard
    rw [hA] at hcard
    have h₃ := split_projection_coordinate_sum_le_of_three_moving_blocks hG hc Y ρ L J (by omega)
      (show Module.finrank F W = 3 * orderOf (p : ZMod q) by rw [hm]; omega)
    dsimp only at h₃
    rw [hm, pow_one, Nat.mul_one, Nat.mul_one] at h₃
    change _ ≤ Nat.card (Submodule F A) * R at h₃
    exact h₃.trans ((Nat.mul_le_mul_right R (show Nat.card (Submodule F A) ≤ 1 from hcard)).trans
      (by rw [one_mul]; exact le_max_right C R))

open Classical in
set_option maxHeartbeats 1300000 in
/-- In relative dimension three at order one, projections outside the
bottom stabilizer fit the central count. Those inside fit the scalar
three-space weight. -/
theorem split_projection_fiber_bound_of_one_dimensional_blocks_in_three {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod q) = 1)
    (J : Subgroup G) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
    let R := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      (if J ≤ linearSubspaceStabilizer ρ L then max C R else C) := by
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  exact (split_projection_fiber_bounds_by_fixed_rank_in_three hG hc Y ρ L hL hi hd hm J).1

open Classical in
set_option maxHeartbeats 1300000 in
/-- When the larger weights lie inside a proper subgroup, the scalar
three-space model bounds the total at the exact index. -/
theorem split_prime_power_total_comparison_of_scalar_three_space_and_proper_subgroup
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3)
    (ψ : Multiplicative (ZMod q) →* (ZMod p)ˣ) (hψ : Function.Injective ψ)
    (S : Subgroup G) (hYS : Y ≤ S) (hst : S ≠ ⊤)
    (hb : ∀ J : Subgroup G, let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
      let n₀ := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        (if J ≤ S then max C n₀ else C)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let Q := V ⧸ L
  let C := Nat.card (Submodule F Q)
  let n₀ := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  by_cases hsize : C ≤ n₀
  swap
  · have hbound (J : Subgroup G) :
        Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤ C := by
      exact (hb J).trans (by rw [max_eq_left (le_of_not_ge hsize)]; split <;> rfl)
    obtain ⟨hcard, hcount⟩ :=
      split_prime_power_total_comparison_of_projection_bounds Y ρ L hL hi hbound
    exact ⟨Multiplicative Q × Multiplicative (Fin a → ZMod q), inferInstance, hcard, hcount⟩
  have ha : a ≠ 0 := by
    intro he
    have ht : Y = ⊤ := Subgroup.index_eq_one.mp (by simpa only [he, pow_zero] using hi)
    exact hst (top_unique (ht ▸ hYS))
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  have hbound (J : Subgroup G) :
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        (if J ≤ S then n₀ else C) := by
    exact (hb J).trans_eq (by rw [max_eq_right hsize])
  have hsource :=
    split_interval_card_le_of_proper_subgroup_projection_bounds Y ρ L hL hi hsize S hYS hst hbound
  let T := Multiplicative ((Fin b → ZMod q) × ZMod q)
  let pr : T →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
        map_one' := rfl, map_mul' := fun _ _ => rfl }
  let χ := ψ.comp pr
  let α := (extensionFieldUnitAction F F Q).comp χ
  let D := Multiplicative Q ⋊[linearActionMulAut α] T
  have hT : Nat.card T = q ^ (b + 1) := by
    change Nat.card ((Fin b → ZMod q) × ZMod q) = _
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card, pow_succ]
  have hTe : Nat.card (Subgroup (Multiplicative (Fin (b + 1) → ZMod q))) = Nat.card (Subgroup T) := by
    let Fq := ZMod q
    have he : Module.finrank Fq (Fin (b + 1) → Fq) = Module.finrank Fq ((Fin b → Fq) × Fq) := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
    let e := (LinearEquiv.ofFinrankEq _ _ he).toAddEquiv.toMultiplicative
    exact Nat.card_congr (e.mapSubgroup).toEquiv
  have hn := card_unmarked_subgroups_le_card_active_projections (b := b) ψ hψ
  dsimp only at hsource hn
  rw [hTe] at hsource
  have hcount := (hsource.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _)).trans
    (scalar_three_space_model_card_ge_of_active_projection_count hc hT hd χ hsize)
  refine ⟨D, inferInstance, ?_, hcount⟩
  let : Fintype Q := Fintype.ofFinite _
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hT,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, hi, htop, finrank_top]
  exact congrArg (· * q ^ (b + 1)) hQ

/-- For order one and relative dimension three, a proper bottom
stabilizer supplies the scalar model comparison. -/
theorem split_prime_power_total_comparison_three_of_one_dimensional_blocks_of_proper_stabilizer
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod q) = 1)
    (hst : linearSubspaceStabilizer ρ L ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  exact split_prime_power_total_comparison_of_scalar_three_space_and_proper_subgroup
    hc Y ρ L hL hi hd ψ hψ (linearSubspaceStabilizer ρ L)
    (fun y hy => ⟨hL y hy, hL y⁻¹ (Y.inv_mem hy)⟩) hst
    (split_projection_fiber_bound_of_one_dimensional_blocks_in_three hG hc Y ρ L hL hi hd hm)

/-- The proper-stabilizer dimension-three comparison lifts through a
Sylow restriction with the indicated stabilizer. -/
theorem coprime_prime_power_total_comparison_three_of_one_dimensional_blocks_of_proper_stabilizer
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 3)
    (hm : orderOf (p : ZMod q) = 1) (P : Sylow q G)
    (hst :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      linearSubspaceStabilizer ρ L ≠ ⊤) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_three_of_one_dimensional_blocks_of_proper_stabilizer
      P.isPGroup' hc Y ρ L hL hy hd hm hst
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- The scalar three-space model realizes the marked count for a cyclic
character whose kernel contains the bottom projection. -/
theorem split_prime_power_total_comparison_of_scalar_three_space_and_marked_character
    {G V : Type u} {A : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    [Group A] [Finite A] [IsCyclic A] [Nontrivial A]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3)
    (ψ : Multiplicative (ZMod q) →* (ZMod p)ˣ) (hψ : Function.Injective ψ)
    (χ : G →* A) (hχsurj : Function.Surjective χ) (hYχ : Y ≤ χ.ker)
    (hsize : Nat.card (Submodule (ZMod p) (V ⧸ L)) ≤ p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p))
    (hsource : let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      let I := {J : Subgroup G // Y ≤ J}
      let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
      let n₀ := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
      Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card I + (n₀ - C) *
        Nat.card {J : I // ¬ J.val ≤ χ.ker}) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let I := {J : Subgroup G // Y ≤ J}
  let C := Nat.card (Submodule F Q)
  let n₀ := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
  let P (J : Subgroup G) := ¬ J ≤ χ.ker
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  have ha : a ≠ 0 := by
    intro he
    have ht : Y = ⊤ := Subgroup.index_eq_one.mp (by simpa only [he, pow_zero] using hi)
    have hsub : (⊤ : Subgroup G) ≤ χ.ker := ht ▸ hYχ
    obtain ⟨x, hx⟩ := exists_ne (1 : A)
    obtain ⟨g, rfl⟩ := hχsurj x
    exact hx (MonoidHom.mem_ker.mp (hsub (Subgroup.mem_top g)))
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  obtain ⟨i, hiMark⟩ := cyclic_character_projection_embedding hG χ hχsurj Y hYχ hi
  let T := Multiplicative ((Fin b → ZMod q) × ZMod q)
  let c : Submodule (ZMod q) ((Fin b → ZMod q) × ZMod q) ≃ Subgroup T :=
    (AddSubgroup.toZModSubmodule q).symm.toEquiv.trans AddSubgroup.toSubgroup.toEquiv
  let ι := i.trans c.toEmbedding
  let pr : T →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
        map_one' := rfl, map_mul' := fun _ _ => rfl }
  let γ := ψ.comp pr
  let α := (extensionFieldUnitAction F F Q).comp γ
  let D := Multiplicative Q ⋊[linearActionMulAut α] T
  have hmark (J : I) (hJ : P J.val) : γ.comp (ι J).subtype ≠ 1 := by
    intro hh
    apply hJ
    apply (hiMark J).2.mp
    intro x hx
    have hx' : Multiplicative.ofAdd x ∈ ι J := hx
    have heq := DFunLike.congr_fun hh (⟨Multiplicative.ofAdd x, hx'⟩ : ι J)
    change ψ (Multiplicative.ofAdd x.2) = 1 at heq
    exact LinearMap.mem_ker.mpr (show x.2 = 0 from hψ (heq.trans (map_one ψ).symm))
  let η (J : {J : I // P J.val}) : {U : Subgroup T // γ.comp U.subtype ≠ 1} :=
    ⟨ι J.val, hmark J.val J.property⟩
  have hi₀ := Nat.card_le_card_of_injective η
    (fun _ _ h => Subtype.ext (ι.injective (congrArg Subtype.val h)))
  have hi₁ := Finite.card_le_of_embedding ι
  have hT : Nat.card T = q ^ (b + 1) := by
    change Nat.card ((Fin b → ZMod q) × ZMod q) = _
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card, pow_succ]
  change Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card I + (n₀ - C) * Nat.card {J : I // P J.val} at hsource
  have hcount := (hsource.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hi₁) (Nat.mul_le_mul_left _ hi₀))).trans
    (scalar_three_space_model_card_ge_of_active_projection_count hc hT hd γ hsize)
  refine ⟨D, inferInstance, ?_, hcount⟩
  let : Fintype Q := Fintype.ofFinite _
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hT,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, show Y.index = q ^ (b + 1) from hi, htop, finrank_top]
  exact congrArg (· * q ^ (b + 1)) hQ

set_option maxHeartbeats 1300000 in
/-- An irreducible three-dimensional action with cyclic quotient-action image admits the exact
index comparison. An active bottom has zero fixed space. A trivial bottom
allows the cyclic image to detect precisely the active projections. -/
theorem split_prime_power_total_comparison_three_of_irreducible_cyclic_image {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod q) = 1)
    (hirr : ∀ U : Submodule (ZMod p) (V ⧸ L),
      (∀ g, ∀ v ∈ U, quotientModuleAction ρ L hL g v ∈ U) → U = ⊥ ∨ U = ⊤)
    [IsCyclic (quotientModuleAction ρ L hL).range] :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let χ := β.rangeRestrict
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let C := Nat.card (Submodule F Q)
  let R := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
  let D := Multiplicative Q × Multiplicative (Fin a → ZMod q)
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Finite β.range := Finite.of_surjective χ β.rangeRestrict_surjective
  by_cases hY : β.comp Y.subtype = 1
  swap
  · let : CommGroup β.range := IsCyclic.commGroup
    have hfix (g : G) (v : Q) (hv : v ∈ linear_fixed_submodule Y β) :
        β g v ∈ linear_fixed_submodule Y β := by
      intro y hy
      have hh : β y * β g = β g * β y :=
        congrArg Subtype.val (mul_comm (χ y) (χ g))
      change (β y * β g) v = β g v
      rw [hh]
      change β g (β y v) = β g v
      rw [hv y hy]
    exact ⟨D, inferInstance, split_prime_power_total_comparison_of_irreducible_and_invariant_bottom_fixed
      hG hc Y ρ L hL hi hY hirr hfix⟩
  have hker (J : Subgroup G) : J ≤ χ.ker ↔ β.comp J.subtype = 1 := by
    constructor
    · intro h
      apply MonoidHom.ext
      intro g
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp (h g.property))
    · intro h g hg
      exact MonoidHom.mem_ker.mpr (Subtype.ext (DFunLike.congr_fun h (⟨g, hg⟩ : J)))
  have hb (J : Subgroup G) :
      Nat.card {U : {U : Subgroup E // B ≤ U} // U.val.map SemidirectProduct.rightHom = J} ≤
        (if ¬ J ≤ χ.ker then max C R else C) := by
    by_cases hJ : J ≤ χ.ker
    · rw [if_neg (not_not.mpr hJ)]
      let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
      rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
      exact split_inactive_projection_coordinate_sum_le Y ρ L J
        ((saturatedProjectionAction_eq_one_iff_of_invariant ρ L hL J).mpr ((hker J).mp hJ))
    · rw [if_pos hJ]
      have h := split_projection_fiber_bound_of_one_dimensional_blocks_in_three
        hG hc Y ρ L (fun g _ => hL g) hi hd hm J
      dsimp only at h
      rwa [if_pos (show J ≤ linearSubspaceStabilizer ρ L from fun g _ => ⟨hL g, hL g⁻¹⟩)] at h
  have hcentral (h : ∀ J : Subgroup G, (if ¬ J ≤ χ.ker then max C R else C) ≤ C) :
      Nat.card D = B.index ∧ Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) :=
    split_prime_power_total_comparison_of_projection_bounds Y ρ L (fun g _ => hL g) hi
      (fun J => (hb J).trans (h J))
  by_cases hsize : C ≤ R
  swap
  · exact ⟨D, inferInstance, hcentral (fun J => by rw [max_eq_left (le_of_not_ge hsize)]; split <;> rfl)⟩
  by_cases hβ : β = 1
  · have hh (J : Subgroup G) : J ≤ χ.ker := (hker J).mpr (by simp [hβ])
    exact ⟨D, inferInstance, hcentral (fun J => by rw [if_neg (not_not.mpr (hh J))])⟩
  let : Nontrivial β.range := by
    by_contra! h
    apply hβ
    apply MonoidHom.ext
    intro g
    exact congrArg Subtype.val (Subsingleton.elim (χ g) 1)
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  have hs := split_interval_card_le_of_marked_projection_bounds Y ρ L (fun g _ => hL g)
    (fun J => ¬ J ≤ χ.ker) C (R - C)
    (fun J => (hb J).trans_eq (by rw [max_eq_right hsize]; split <;> omega))
  exact split_prime_power_total_comparison_of_scalar_three_space_and_marked_character hG hc Y ρ L
    (fun g _ => hL g) hi hd ψ hψ χ β.rangeRestrict_surjective ((hker Y).mpr hY) hsize hs

/-- In scalar coordinates, the fixed vectors have support only among
the characters trivial on the subgroup. -/
theorem mem_fixed_submodule_iff_of_diagonal_action {G F V ι : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) (J : Subgroup G)
    (e : V ≃ₗ[F] (ι → F)) (χ : ι → G →* Fˣ)
    (he : ∀ g v i, e (ρ g v) i = (χ i g : F) * e v i) (v : V) :
    v ∈ linear_fixed_submodule J ρ ↔ ∀ i, (χ i).comp J.subtype ≠ 1 → e v i = 0 := by
  constructor
  · intro hv i hi
    have hh := (mem_scalar_fixed_line_iff (χ i) J (e v i)).mpr (fun g hg => by
      rw [← he, hv g hg])
    rwa [if_neg hi, Submodule.mem_bot] at hh
  · intro hv g hg
    apply e.injective
    funext i
    rw [he]
    by_cases h : (χ i).comp J.subtype = 1
    · have hh : χ i g = 1 := DFunLike.congr_fun h (⟨g, hg⟩ : J)
      rw [hh, Units.val_one, one_mul]
    · rw [hv i h, mul_zero]

/-- The fixed dimension of a diagonal action counts its trivial
coordinate characters. -/
theorem finrank_fixed_submodule_of_diagonal_action {G F V ι : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V] [Finite ι]
    (ρ : G →* V ≃ₗ[F] V) (J : Subgroup G)
    (e : V ≃ₗ[F] (ι → F)) (χ : ι → G →* Fˣ)
    (he : ∀ g v i, e (ρ g v) i = (χ i g : F) * e v i) :
    Module.finrank F (linear_fixed_submodule J ρ) =
      Nat.card {i // (χ i).comp J.subtype = 1} := by
  classical
  let A := linear_fixed_submodule J ρ
  let I := {i // (χ i).comp J.subtype = 1}
  let : Fintype I := Fintype.ofFinite _
  let f : A →ₗ[F] (I → F) :=
    { toFun := fun v i => e v.val i.val
      map_add' := fun u v => by funext i; exact congrFun (map_add e u.val v.val) i.val
      map_smul' := fun c v => by funext i; exact congrFun (map_smul e c v.val) i.val }
  have hf : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    apply e.injective
    funext i
    by_cases h : (χ i).comp J.subtype = 1
    · exact congrFun heq ⟨i, h⟩
    · rw [(mem_fixed_submodule_iff_of_diagonal_action ρ J e χ he x.val).mp x.property i h,
        (mem_fixed_submodule_iff_of_diagonal_action ρ J e χ he y.val).mp y.property i h]
  have hs : Function.Surjective f := by
    intro x
    let y (i : ι) := if h : (χ i).comp J.subtype = 1 then x ⟨i, h⟩ else 0
    have hv : e.symm y ∈ A := (mem_fixed_submodule_iff_of_diagonal_action ρ J e χ he _).mpr (fun i h => by
      rw [e.apply_symm_apply]
      exact dif_neg h)
    refine ⟨⟨e.symm y, hv⟩, ?_⟩
    funext i
    change e (e.symm y) i.val = x i
    rw [e.apply_symm_apply]
    exact dif_pos i.property
  exact (LinearEquiv.ofBijective f ⟨hf, hs⟩).finrank_eq.trans
    ((Module.finrank_fintype_fun_eq_card F).trans Nat.card_eq_fintype_card.symm)

set_option maxHeartbeats 1300000 in
/-- Two distinct stable scalar coordinates suffice to bound the interval.
A projection fixing both fits the central count, a projection moving one
gets a partial supplement, and a projection moving both can use the full weight. -/
theorem split_interval_card_le_of_two_scalar_marks_in_three {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod q) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (Fin 3 → ZMod p)) (χ : Fin 3 → G →* (ZMod p)ˣ)
    (he : ∀ g v i, e (quotientModuleAction ρ L hL g v) i = (χ i g : ZMod p) * e v i)
    (i j : Fin 3) (hij : i ≠ j) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let I := {J : Subgroup G // Y ≤ J}
    let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
    let R := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
    Nat.card {K : Subgroup E // B ≤ K} ≤ C * Nat.card I + (R - C) *
      max (Nat.card {J : I // (χ i).comp J.val.subtype ≠ 1})
        (Nat.card {J : I // (χ j).comp J.val.subtype ≠ 1}) := by
  classical
  let F := ZMod p
  let I := {J : Subgroup G // Y ≤ J}
  let C := Nat.card (Submodule F (V ⧸ L))
  let R := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
  let R₂ := p ^ 2 + 1 + (p + 1) * p
  let n := R - C
  let s := 2 * R₂ - C
  let P (k : Fin 3) (J : I) := (χ k).comp J.val.subtype ≠ 1
  let : Fintype I := Fintype.ofFinite _
  have hp := (Fact.out : p.Prime).two_le
  have hp₂ := Nat.pow_le_pow_left hp 2
  have hp₃ : p ^ 3 ≥ 2 * p ^ 2 := by
    rw [show 3 = 1 + 2 by decide, pow_add, pow_one]
    exact Nat.mul_le_mul_right _ hp
  have hp₄ : p ^ 4 ≥ 4 * p ^ 2 := by
    rw [show 4 = 2 + 2 by decide, pow_add]
    exact Nat.mul_le_mul_right _ hp₂
  have hpoly : 4 * R₂ ≤ R := by
    dsimp [R₂, R]
    nlinarith [Nat.mul_le_mul_right p hp]
  have hsn : 2 * s ≤ n := by dsimp [s, n]; omega
  let w (J : I) := C + @ite ℕ (P i J) (Classical.propDecidable _) (n - s) 0 +
    @ite ℕ (P j J) (Classical.propDecidable _) s 0
  refine (split_interval_card_le_sum_of_projection_weights Y ρ L (fun g _ => hL g) w ?_).trans
    (sum_two_mark_weights_le_max (P i) (P j) n s C (by omega))
  intro J
  dsimp only [w]
  let : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
  have hb := split_projection_fiber_bounds_by_fixed_rank_in_three hG hc Y ρ L (fun g _ => hL g) hi hd hm J.val
  dsimp only at hb
  have hrank := (finrank_fixed_saturated_eq_of_invariant ρ L hL J.val).trans
    (finrank_fixed_submodule_of_diagonal_action (quotientModuleAction ρ L hL) J.val e χ he)
  let S := {k : Fin 3 // (χ k).comp J.val.subtype = 1}
  have hone (k : Fin 3) (h : ¬ P k J) : 1 ≤ Nat.card S := by
    have : Nonempty S := ⟨⟨k, not_not.mp h⟩⟩
    exact Nat.card_pos
  by_cases h₁ : P i J <;> by_cases h₂ : P j J
  · rw [if_pos h₁, if_pos h₂]
    have hJ : J.val ≤ linearSubspaceStabilizer ρ L := fun g _ => ⟨hL g, hL g⁻¹⟩
    have h := hb.1
    rw [if_pos hJ] at h
    exact h.trans (show max C R ≤ C + (n - s) + s by dsimp [n] at *; omega)
  · rw [if_pos h₁, if_neg h₂, add_zero]
    exact (hb.2.1 (hrank.symm ▸ hone j h₂)).trans
      (show max C (2 * R₂) ≤ C + (n - s) by dsimp [s] at *; omega)
  · rw [if_neg h₁, if_pos h₂, add_zero]
    exact (hb.2.1 (hrank.symm ▸ hone i h₁)).trans
      (show max C (2 * R₂) ≤ C + s by dsimp [s]; omega)
  · rw [if_neg h₁, if_neg h₂, add_zero, add_zero]
    let f (z : Bool) : S := if z then ⟨i, not_not.mp h₁⟩ else ⟨j, not_not.mp h₂⟩
    have hf : Function.Injective f := by
      intro x y heq
      cases x <;> cases y <;> first | rfl | exact False.elim (hij (by
        have h := congrArg Subtype.val heq
        first | exact h | exact h.symm))
    exact hb.2.2 (hrank.symm ▸ (show 2 ≤ Nat.card S by simpa using Nat.card_le_card_of_injective f hf))

/-- A cyclic character trivial on the bottom realizes a marked bound
for a three-dimensional coefficient space. -/
theorem split_prime_power_total_comparison_three_of_cyclic_mark {G V : Type u} {A : Type*} [Group A] [Finite A] [IsCyclic A]
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod q) = 1)
    (χ : G →* A) (hY : χ.comp Y.subtype = 1)
    (hsource : let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      let I := {J : Subgroup G // Y ≤ J}
      let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
      let R := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
      Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card I + (R - C) *
        Nat.card {J : I // χ.comp J.val.subtype ≠ 1}) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let Q := V ⧸ L
  let I := {J : Subgroup G // Y ≤ J}
  let C := Nat.card (Submodule F Q)
  let R := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
  let D := Multiplicative Q × Multiplicative (Fin a → ZMod q)
  let P (J : I) := χ.comp J.val.subtype ≠ 1
  change Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card I + (R - C) *
    Nat.card {J : I // P J} at hsource
  have hcentral (hh : (R - C) * Nat.card {J : I // P J} = 0) :
      Nat.card D = B.index ∧ Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
    apply split_prime_power_total_comparison_of_count_bound Y ρ L hL hi
    rw [hh, add_zero, Nat.mul_comm] at hsource
    exact hsource
  by_cases hsize : C ≤ R
  swap
  · exact ⟨D, inferInstance, hcentral (by rw [Nat.sub_eq_zero_of_le (le_of_not_ge hsize), zero_mul])⟩
  by_cases hχ : χ = 1
  · have : IsEmpty {J : I // P J} := ⟨fun J => J.property (by simp [P, hχ])⟩
    exact ⟨D, inferInstance, hcentral (by rw [Nat.card_of_isEmpty, mul_zero])⟩
  let χr := χ.rangeRestrict
  let : Nontrivial χ.range := by
    by_contra! h
    apply hχ
    apply MonoidHom.ext
    intro g
    exact congrArg Subtype.val (Subsingleton.elim (χr g) 1)
  have hker (J : Subgroup G) : J ≤ χr.ker ↔ χ.comp J.subtype = 1 := by
    constructor
    · intro h
      apply MonoidHom.ext
      intro g
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp (h g.property))
    · intro h g hg
      exact MonoidHom.mem_ker.mpr (Subtype.ext (DFunLike.congr_fun h (⟨g, hg⟩ : J)))
  have hmarks : Nat.card {J : I // P J} = Nat.card {J : I // ¬ J.val ≤ χr.ker} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun J => not_congr (hker J.val).symm))
  rw [hmarks] at hsource
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  exact split_prime_power_total_comparison_of_scalar_three_space_and_marked_character hG hc Y ρ L hL hi
    hd ψ hψ χr χ.rangeRestrict_surjective ((hker Y).mpr hY) hsize hsource

/-- A scalar character trivial on the bottom realizes a marked bound
for a three-dimensional coefficient space. -/
theorem split_prime_power_total_comparison_three_of_scalar_mark {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod q) = 1)
    (χ : G →* (ZMod p)ˣ) (hY : χ.comp Y.subtype = 1)
    (hsource : let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      let I := {J : Subgroup G // Y ≤ J}
      let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
      let R := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
      Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card I + (R - C) *
        Nat.card {J : I // χ.comp J.val.subtype ≠ 1}) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) :=
  split_prime_power_total_comparison_three_of_cyclic_mark hG hc Y ρ L hL hi hd hm χ hY hsource

set_option maxHeartbeats 1300000 in
/-- Every diagonal action on an invariant three-dimensional coefficient
quotient admits the exact-index total comparison. -/
theorem split_prime_power_total_comparison_three_of_invariant_diagonal {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod q) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (Fin 3 → ZMod p)) (χ : Fin 3 → G →* (ZMod p)ˣ)
    (he : ∀ g v k, e (quotientModuleAction ρ L hL g v) k = (χ k g : ZMod p) * e v k) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let I := {J : Subgroup G // Y ≤ J}
  let C := Nat.card (Submodule F Q)
  let R := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
  let P (k : Fin 3) (J : Subgroup G) := (χ k).comp J.subtype ≠ 1
  let hLg := fun g (_ : g ∈ Y) => hL g
  by_cases htwo : ∃ i j : Fin 3, i ≠ j ∧ ¬ P i Y ∧ ¬ P j Y
  · obtain ⟨i, j, hij, hi₀, hj₀⟩ := htwo
    have hh := split_interval_card_le_of_two_scalar_marks_in_three hG hc Y ρ L hL hi hd hm e χ he i j hij
    let A₁ := Nat.card {J : I // P i J.val}
    let A₂ := Nat.card {J : I // P j J.val}
    change Nat.card _ ≤ _ + _ * max A₁ A₂ at hh
    by_cases h : A₁ ≤ A₂
    · rw [max_eq_right h] at hh
      exact split_prime_power_total_comparison_three_of_scalar_mark hG hc Y ρ L hLg hi hd hm (χ j)
        (not_not.mp hj₀) hh
    · rw [max_eq_left (le_of_not_ge h)] at hh
      exact split_prime_power_total_comparison_three_of_scalar_mark hG hc Y ρ L hLg hi hd hm (χ i)
        (not_not.mp hi₀) hh
  by_cases hone : ∃ i : Fin 3, ¬ P i Y
  · obtain ⟨i, hi₀⟩ := hone
    apply split_prime_power_total_comparison_three_of_scalar_mark hG hc Y ρ L hLg hi hd hm (χ i)
      (not_not.mp hi₀)
    apply split_interval_card_le_of_marked_projection_bounds Y ρ L hLg (P i) C (R - C)
    intro J
    dsimp only
    by_cases hJ : P i J
    · rw [if_pos hJ]
      have hb := split_projection_fiber_bound_of_one_dimensional_blocks_in_three
        hG hc Y ρ L hLg hi hd hm J
      dsimp only at hb
      rw [if_pos (show J ≤ linearSubspaceStabilizer ρ L from fun g _ => ⟨hL g, hL g⁻¹⟩)] at hb
      exact hb.trans (show max C R ≤ C + (R - C) by omega)
    · rw [if_neg hJ, add_zero]
      let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
      rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hLg hi J]
      apply split_projection_coordinate_sum_le_of_unit_multiplicity Y ρ L J
      intro z
      apply splitCoordinateMultiplicity_eq_one_of_equal_fixed_submodules hG hc Y ρ L hL z.val
      rw [z.property]
      have hYJ : Y ≤ J := z.property ▸ z.val.property.1
      have hsame (k : Fin 3) : P k Y ↔ P k J := by
        by_cases hki : k = i
        · subst k
          exact ⟨fun h => (hi₀ h).elim, fun h => (hJ h).elim⟩
        have hY : P k Y := by
          by_contra h
          exact htwo ⟨i, k, Ne.symm hki, hi₀, not_not.mpr h⟩
        refine ⟨fun _ h => hY ?_, fun _ => hY⟩
        apply MonoidHom.ext
        intro g
        exact DFunLike.congr_fun h (⟨g.val, hYJ g.property⟩ : J)
      ext v
      rw [mem_fixed_submodule_iff_of_diagonal_action β Y e χ he,
        mem_fixed_submodule_iff_of_diagonal_action β J e χ he]
      exact ⟨fun h k hk => h k ((hsame k).mpr hk), fun h k hk => h k ((hsame k).mp hk)⟩
  have hz : linear_fixed_submodule Y β = ⊥ := by
    apply bot_unique
    intro v hv
    have h := (mem_fixed_submodule_iff_of_diagonal_action β Y e χ he v).mp hv
    rw [Submodule.mem_bot]
    apply e.injective
    funext k
    rw [map_zero]
    exact h k (by by_contra hk; exact hone ⟨k, fun hP => hP hk⟩)
  exact ⟨Multiplicative Q × Multiplicative (Fin a → ZMod q), inferInstance,
    split_prime_power_total_comparison_of_invariant_fixed_eq_bot hG hc Y ρ L hL hi hz⟩

/-- Factor the projected-prime part of the linear group order into scalar
units and geometric sums. -/
theorem factorization_card_linearAut_eq_sum_geometric {p q n : ℕ}
    [Fact p.Prime] [Fact q.Prime] {V : Type*}
    [AddCommGroup V] [Finite V] [Module (ZMod p) V] (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V = n) :
    (Nat.card (V ≃ₗ[ZMod p] V)).factorization q =
      ((p - 1) ^ n).factorization q + ∑ i : Fin n,
        (∑ j ∈ Finset.range (n - i.val), p ^ j).factorization q := by
  have hp := (Fact.out : p.Prime).one_lt
  have hq : q.Prime := Fact.out
  have hqp : ¬ q ∣ p := hq.coprime_iff_not_dvd.mp hc.symm
  have hmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      (x * y).factorization q = x.factorization q + y.factorization q := by
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
  have hterm (i : Fin n) : (p ^ n - p ^ i.val).factorization q =
      (p - 1).factorization q + (∑ j ∈ Finset.range (n - i.val), p ^ j).factorization q := by
    let m := n - i.val
    let s := ∑ j ∈ Finset.range m, p ^ j
    have hsum : p ^ m - 1 = s * (p - 1) := (geom_sum_mul_of_one_le hp.le m).symm
    have he : p ^ n - p ^ i.val = p ^ i.val * (p ^ m - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le i.isLt.le]
    have hx : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hs₀ : s ≠ 0 := by
      intro h
      rw [h, zero_mul] at hsum
      exact (Nat.sub_pos_of_lt (one_lt_pow₀ hp (Nat.sub_pos_of_lt i.isLt).ne')).ne' hsum
    have h₀ : p - 1 ≠ 0 := by omega
    rw [he, hsum, hmul (pow_ne_zero _ hx) (mul_ne_zero hs₀ h₀), hmul hs₀ h₀,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hqp (hq.dvd_of_dvd_pow h)),
      zero_add, Nat.add_comm]
  rw [card_prime_linearAut, hd, Nat.factorization_prod_apply]
  · simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.factorization_pow, Finsupp.smul_apply]
  · intro i _
    exact (Nat.sub_pos_of_lt ((pow_lt_pow_iff_right₀ hp).mpr i.isLt)).ne'

/-- At order one, the scalar units account for the Sylow order whenever the
projected prime exceeds the dimension. -/
theorem factorization_card_linearAut_of_order_one_of_dimension_lt_prime {p q n : ℕ}
    [Fact p.Prime] [Fact q.Prime] {V : Type*}
    [AddCommGroup V] [Finite V] [Module (ZMod p) V] (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V = n) (hm : orderOf (p : ZMod q) = 1) (hn : n < q) :
    (Nat.card (V ≃ₗ[ZMod p] V)).factorization q = ((p - 1) ^ n).factorization q := by
  have hpq : (p : ZMod q) = 1 := orderOf_eq_one_iff.mp hm
  rw [factorization_card_linearAut_eq_sum_geometric hc hd]
  suffices hh : (∑ i : Fin n, (∑ j ∈ Finset.range (n - i.val), p ^ j).factorization q) = 0 by
    rw [hh, add_zero]
  apply Finset.sum_eq_zero
  intro i _
  let m := n - i.val
  let s := ∑ j ∈ Finset.range m, p ^ j
  have hm₀ : 0 < m := Nat.sub_pos_of_lt i.isLt
  have hm₁ : m < q := (Nat.sub_le n i.val).trans_lt hn
  change s.factorization q = 0
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have hh := (ZMod.natCast_eq_zero_iff s q).mpr h
  have hsm : (s : ZMod q) = m := by
    dsimp [s]
    push_cast
    simp [hpq]
  rw [hsm] at hh
  exact (not_le_of_gt hm₁) (Nat.le_of_dvd hm₀ ((ZMod.natCast_eq_zero_iff m q).mp hh))

set_option maxHeartbeats 1300000 in
/-- At order one, an action in dimension below the projected prime is
conjugate to prime-field scalar characters. -/
theorem exists_scalar_characters_of_order_one_of_dimension_lt_prime {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q n : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V = n) (hm : orderOf (p : ZMod q) = 1) (hn : n < q)
    (ρ : G →* V ≃ₗ[ZMod p] V) :
    let F := ZMod p
    ∃ (e : V ≃ₗ[F] (Fin n → F)) (χ : Fin n → G →* Fˣ),
      ∀ g v k, e (ρ g v) k = (χ k g : F) * e v k := by
  let F := ZMod p
  let H := Fin n → Fˣ
  let A := V ≃ₗ[F] V
  have he : Module.finrank F (Fin n → F) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let e : V ≃ₗ[F] (Fin n → F) := LinearEquiv.ofFinrankEq _ _ (hd.trans he.symm)
  let a := extensionFieldUnitAction F F F
  let f : H →* A :=
    { toFun := fun u => (e.trans (LinearEquiv.piCongrRight (fun i => a (u i)))).trans e.symm
      map_one' := by
        ext v
        apply e.injective
        funext i
        change e (e.symm (fun i => a 1 (e v i))) i = e v i
        rw [e.apply_symm_apply, map_one]
        rfl
      map_mul' := by
        intro u w
        ext v
        apply e.injective
        funext i
        change e (e.symm (fun i => a (u i * w i) (e v i))) i =
          e (e.symm (fun i => a (u i) (e (e.symm (fun j => a (w j) (e v j))) i))) i
        rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply, map_mul]
        rfl }
  have hf : Function.Injective f := by
    intro x y heq
    funext i
    apply Units.ext
    have hh := DFunLike.congr_fun heq (e.symm (fun _ => 1))
    have h := congrFun (congrArg e hh) i
    change e (e.symm (fun j => a (x j) (e (e.symm (fun _ => 1)) j))) i =
      e (e.symm (fun j => a (y j) (e (e.symm (fun _ => 1)) j))) i at h
    simp only [e.apply_symm_apply] at h
    change (x i : F) * 1 = (y i : F) * 1 at h
    simpa only [mul_one] using h
  let : Finite A := Finite.of_injective (fun a : A => (a : V → V)) DFunLike.coe_injective
  let P : Sylow q H := Classical.choice inferInstance
  let M := (P : Subgroup H).map f
  let eP := (P : Subgroup H).equivMapOfInjective f hf
  have hH : Nat.card H = (p - 1) ^ n := by
    change Nat.card (Fin n → Fˣ) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_units, Nat.card_eq_fintype_card (α := F), ZMod.card]
  have hM : Nat.card M = q ^ (Nat.card A).factorization q := by
    rw [← Nat.card_congr eP.toEquiv, P.card_eq_multiplicity, hH,
      factorization_card_linearAut_of_order_one_of_dimension_lt_prime hc hd hm hn]
  let S := Sylow.ofCard M hM
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  obtain ⟨T, hT⟩ := (hG.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨c, hconj⟩ := MulAction.exists_smul_eq A T S
  let t : G →* M := ((MulAut.conj c).toMonoidHom.comp ρ).codRestrict M (fun g => by
    have hg : (MulAut.conj c) (ρ g) ∈ ((c • T : Sylow q A) : Subgroup A) := by
      rw [Sylow.coe_subgroup_smul]
      exact Subgroup.smul_mem_pointwise_smul_iff.mpr (hT ⟨g, rfl⟩)
    rw [hconj] at hg
    exact hg)
  let χ := (P : Subgroup H).subtype.comp (eP.symm.toMonoidHom.comp t)
  let η (i : Fin n) : G →* Fˣ :=
    { toFun := fun g => χ g i
      map_one' := congrFun (map_one χ) i
      map_mul' := fun g h => congrFun (map_mul χ g h) i }
  refine ⟨c.trans e, η, fun g v k => ?_⟩
  have hh : f (χ g) = (MulAut.conj c) (ρ g) :=
    congrArg Subtype.val (eP.apply_symm_apply (t g))
  have hv := DFunLike.congr_fun hh (c v)
  change e.symm (fun j => (η j g : F) * e (c v) j) = c (ρ g (c.symm (c v))) at hv
  rw [c.symm_apply_apply] at hv
  change e (c (ρ g v)) k = (η k g : F) * e (c v) k
  simpa only [e.apply_symm_apply] using (congrFun (congrArg e hv) k).symm


/-- For projected prime greater than three and order one, the three
prime-field scalar factors account for the Sylow order. -/
theorem factorization_card_linearAut_three_of_order_one {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {V : Type*} [AddCommGroup V] [Finite V] [Module (ZMod p) V] (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V = 3) (hm : orderOf (p : ZMod q) = 1) (hq₃ : 3 < q) :
    (Nat.card (V ≃ₗ[ZMod p] V)).factorization q = ((p - 1) ^ 3).factorization q :=
  factorization_card_linearAut_of_order_one_of_dimension_lt_prime hc hd hm hq₃

/-- Over a projected prime greater than three, a three-dimensional
order-one action is conjugate to three prime-field scalar characters. -/
theorem exists_three_scalar_characters_of_three_dimensional_action {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V = 3) (hm : orderOf (p : ZMod q) = 1) (hq₃ : 3 < q)
    (ρ : G →* V ≃ₗ[ZMod p] V) :
    let F := ZMod p
    ∃ (e : V ≃ₗ[F] (Fin 3 → F)) (χ : Fin 3 → G →* Fˣ),
      ∀ g v k, e (ρ g v) k = (χ k g : F) * e v k :=
  exists_scalar_characters_of_order_one_of_dimension_lt_prime hG hc hd hm hq₃ ρ

/-- The diagonal comparison applies to every invariant order-one three-space at a projected prime greater than three. -/
theorem split_prime_power_total_comparison_three_of_invariant_of_projected_prime_gt_three {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod q) = 1)
    (hq₃ : 3 < q) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  obtain ⟨e, χ, he⟩ := exists_three_scalar_characters_of_three_dimensional_action
    hG hc hd hm hq₃ (quotientModuleAction ρ L hL)
  exact split_prime_power_total_comparison_three_of_invariant_diagonal hG hc Y ρ L hL hi hd hm e χ he

/-- At a projected prime greater than three, the relative three-dimensional
order-one comparison holds through Sylow restriction. -/
theorem coprime_prime_power_total_comparison_three_of_one_dimensional_blocks_of_projected_prime_gt_three
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 3)
    (hm : orderOf (p : ZMod q) = 1) (hq₃ : 3 < q) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let P : Sylow q G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  by_cases hst : linearSubspaceStabilizer ρ L = ⊤
  swap
  · exact coprime_prime_power_total_comparison_three_of_one_dimensional_blocks_of_proper_stabilizer
      S B hi hc hd hm P hst
  have hLg (g : P) : ∀ v ∈ L, ρ g v ∈ L :=
    (show g ∈ linearSubspaceStabilizer ρ L from hst.symm ▸ Subgroup.mem_top g).1
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_three_of_invariant_of_projected_prime_gt_three
      P.isPGroup' hc Y ρ L hLg hy hd hm hq₃
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- The block-diagonal plane and line account for the full binary Sylow order. -/
theorem factorization_card_linearAut_three_eq_plane_mul_line_at_two {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Finite V] [Module (ZMod p) V]
    (hpodd : Odd p) (hd : Module.finrank (ZMod p) V = 3) :
    (Nat.card (V ≃ₗ[ZMod p] V)).factorization 2 =
      (Nat.card ((ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) *
        Nat.card ((ZMod p) ≃ₗ[ZMod p] (ZMod p))).factorization 2 := by
  let F := ZMod p
  let U := F × F
  let : Finite (U ≃ₗ[F] U) := Finite.of_injective (fun a : U ≃ₗ[F] U => (a : U → U)) DFunLike.coe_injective
  let : Finite (F ≃ₗ[F] F) := Finite.of_injective (fun a : F ≃ₗ[F] F => (a : F → F)) DFunLike.coe_injective
  have hU : Module.finrank F U = 2 := by simp [U, Module.finrank_prod]
  have hV : Nat.card (V ≃ₗ[F] V) = (p ^ 3 - 1) * ((p ^ 3 - p) * (p ^ 3 - p ^ 2)) := by
    rw [card_prime_linearAut, hd, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_zero, mul_one]
    change (p ^ 3 - p ^ 0) * ((p ^ 3 - p ^ 1) * (p ^ 3 - p ^ 2)) = _
    simp only [pow_zero, pow_one]
  have h₂ : Nat.card (U ≃ₗ[F] U) = (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [card_prime_linearAut, hU, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change (p ^ 2 - p ^ 0) * (p ^ 2 - p ^ 1) = _
    simp only [pow_zero, pow_one]
  have h₁ : Nat.card (F ≃ₗ[F] F) = p - 1 := by
    rw [card_prime_linearAut, Module.finrank_self, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change p ^ 1 - p ^ 0 = _
    simp only [pow_zero, pow_one]
  have h₃ : p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1) := by
    rw [Nat.mul_sub_right_distrib, one_mul]
    have h : p * (p ^ 2 + p + 1) = p ^ 3 + p ^ 2 + p := by ring
    rw [h]
    omega
  have h₃₁ : p ^ 3 - p = p * (p ^ 2 - 1) := by rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
  have h₃₂ : p ^ 3 - p ^ 2 = p ^ 2 * (p - 1) := by rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
  have h₂₁ : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub_left_distrib, mul_one, pow_two]
  have hcard : Nat.card (V ≃ₗ[F] V) =
      (Nat.card (U ≃ₗ[F] U) * Nat.card (F ≃ₗ[F] F)) * (p ^ 2 * (p ^ 2 + p + 1)) := by
    rw [hV, h₂, h₁, h₃, h₃₁, h₃₂, h₂₁]
    ring
  have hodd : Odd (p ^ 2 * (p ^ 2 + p + 1)) :=
    hpodd.pow.mul ((hpodd.pow.add_odd hpodd).add_odd odd_one)
  have hnd : ¬ 2 ∣ p ^ 2 * (p ^ 2 + p + 1) := by
    rcases hodd with ⟨k, hk⟩
    omega
  change (Nat.card (V ≃ₗ[F] V)).factorization 2 =
    (Nat.card (U ≃ₗ[F] U) * Nat.card (F ≃ₗ[F] F)).factorization 2
  rw [hcard, Nat.factorization_mul (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
    (by have := (Fact.out : p.Prime).one_lt; positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd,
    add_zero]

/-- A binary action on a three-space in odd characteristic admits an invariant plane
and an invariant complementary line. -/
theorem exists_plane_line_decomposition_of_three_dimensional_binary_action {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] (hG : IsPGroup 2 G) (hpodd : Odd p)
    (hd : Module.finrank (ZMod p) V = 3) (ρ : G →* V ≃ₗ[ZMod p] V) :
    let F := ZMod p
    let U := F × F
    ∃ (e : V ≃ₗ[F] (U × F)) (σ : G →* U ≃ₗ[F] U) (τ : G →* F ≃ₗ[F] F),
      ∀ g v, e (ρ g v) = (σ g (e v).1, τ g (e v).2) := by
  let F := ZMod p
  let U := F × F
  let A := V ≃ₗ[F] V
  let H := (U ≃ₗ[F] U) × (F ≃ₗ[F] F)
  have he : Module.finrank F (U × F) = 3 := by simp [U, Module.finrank_prod]
  let e : V ≃ₗ[F] (U × F) := LinearEquiv.ofFinrankEq _ _ (hd.trans he.symm)
  let f : H →* A :=
    { toFun := fun u => (e.trans (u.1.prodCongr u.2)).trans e.symm
      map_one' := by
        ext v
        change e.symm (e v) = v
        exact e.symm_apply_apply v
      map_mul' := by
        intro u w
        ext v
        change e.symm (u.1 (w.1 (e v).1), u.2 (w.2 (e v).2)) =
          e.symm (u.1 (e (e.symm (w.1 (e v).1, w.2 (e v).2))).1,
            u.2 (e (e.symm (w.1 (e v).1, w.2 (e v).2))).2)
        rw [e.apply_symm_apply] }
  have hf : Function.Injective f := by
    intro x y heq
    have hh (u : U) (v : F) : (x.1 u, x.2 v) = (y.1 u, y.2 v) := by
      have hv := e.symm.injective (DFunLike.congr_fun heq (e.symm (u, v)))
      change (x.1 (e (e.symm (u, v))).1, x.2 (e (e.symm (u, v))).2) =
        (y.1 (e (e.symm (u, v))).1, y.2 (e (e.symm (u, v))).2) at hv
      simpa only [e.apply_symm_apply] using hv
    exact Prod.ext (LinearEquiv.ext fun u => congrArg Prod.fst (hh u 0))
      (LinearEquiv.ext fun v => congrArg Prod.snd (hh 0 v))
  let : Finite A := Finite.of_injective (fun a : A => (a : V → V)) DFunLike.coe_injective
  let : Finite (U ≃ₗ[F] U) := Finite.of_injective (fun a : U ≃ₗ[F] U => (a : U → U)) DFunLike.coe_injective
  let : Finite (F ≃ₗ[F] F) := Finite.of_injective (fun a : F ≃ₗ[F] F => (a : F → F)) DFunLike.coe_injective
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 H := Classical.choice inferInstance
  let M := (P : Subgroup H).map f
  let eP := (P : Subgroup H).equivMapOfInjective f hf
  have hM : Nat.card M = 2 ^ (Nat.card A).factorization 2 := by
    rw [← Nat.card_congr eP.toEquiv, P.card_eq_multiplicity,
      factorization_card_linearAut_three_eq_plane_mul_line_at_two hpodd hd]
    rw [show Nat.card H = Nat.card (U ≃ₗ[F] U) * Nat.card (F ≃ₗ[F] F) from Nat.card_prod _ _]
  let S := Sylow.ofCard M hM
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  obtain ⟨T, hT⟩ := (hG.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨c, hconj⟩ := MulAction.exists_smul_eq A T S
  let t : G →* M := ((MulAut.conj c).toMonoidHom.comp ρ).codRestrict M (fun g => by
    have hg : (MulAut.conj c) (ρ g) ∈ ((c • T : Sylow 2 A) : Subgroup A) := by
      rw [Sylow.coe_subgroup_smul]
      exact Subgroup.smul_mem_pointwise_smul_iff.mpr (hT ⟨g, rfl⟩)
    rw [hconj] at hg
    exact hg)
  let χ := (P : Subgroup H).subtype.comp (eP.symm.toMonoidHom.comp t)
  refine ⟨c.trans e, (MonoidHom.fst _ _).comp χ, (MonoidHom.snd _ _).comp χ, fun g v => ?_⟩
  have hh : f (χ g) = (MulAut.conj c) (ρ g) :=
    congrArg Subtype.val (eP.apply_symm_apply (t g))
  have hv := DFunLike.congr_fun hh (c v)
  change e.symm ((χ g).1 (e (c v)).1, (χ g).2 (e (c v)).2) = c (ρ g (c.symm (c v))) at hv
  rw [c.symm_apply_apply] at hv
  change e (c (ρ g v)) = ((χ g).1 (e (c v)).1, (χ g).2 (e (c v)).2)
  simpa only [e.apply_symm_apply] using (congrArg e hv).symm

/-- At order one the degree-three cyclotomic factor contributes exactly one
extra factor of three to the scalar diagonal order. -/
theorem factorization_three_cyclotomic_at_three {p : ℕ} (hm : orderOf (p : ZMod 3) = 1) :
    (p ^ 2 + p + 1).factorization 3 = 1 := by
  have hp : (p : ZMod 3) = 1 := orderOf_eq_one_iff.mp hm
  have hmod : p % 3 = 1 := by
    have h := congrArg ZMod.val hp
    simpa only [ZMod.val_natCast, ZMod.val_one, Nat.reduceMod] using h
  let k := p / 3
  have hk : p = 3 * k + 1 := by
    have h := Nat.mod_add_div p 3
    rw [hmod] at h
    omega
  have he : p ^ 2 + p + 1 = 3 * (3 * (k ^ 2 + k) + 1) := by
    rw [hk]
    ring
  have hn : ¬ 3 ∣ 3 * (k ^ 2 + k) + 1 := by omega
  rw [he, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, add_zero, Nat.prime_three.factorization_self]

/-- An irreducible plane and a complementary line of a block action have
only the four coordinate subspaces as invariant subspaces. -/
theorem invariant_submodule_eq_coordinate_of_irreducible_plane_line {G F U : Type*}
    [Group G] [Field F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (hd : Module.finrank F U = 2) (σ : G →* U ≃ₗ[F] U) (τ : G →* F ≃ₗ[F] F)
    (hirr : ∀ D : Submodule F U, (∀ g u, u ∈ D → σ g u ∈ D) → D = ⊥ ∨ D = ⊤)
    (W : Submodule F (U × F))
    (hW : ∀ g v, v ∈ W → (σ g v.1, τ g v.2) ∈ W) :
    W = ⊥ ∨ W = (⊤ : Submodule F U).prod ⊥ ∨
      W = (⊥ : Submodule F U).prod ⊤ ∨ W = ⊤ := by
  let I := W.comap (LinearMap.inl F U F)
  let A := W.map (LinearMap.fst F U F)
  let B := W.comap (LinearMap.inr F U F)
  have hI : I = ⊥ ∨ I = ⊤ :=
    hirr I fun g u hu => by
      change (σ g u, 0) ∈ W
      simpa using hW g (u, 0) hu
  have hA : A = ⊥ ∨ A = ⊤ := hirr A fun g u hu => by
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    exact Submodule.mem_map.mpr ⟨_, hW g v hv, rfl⟩
  have hB : B = ⊥ ∨ B = ⊤ := by
    by_cases h : B = ⊥
    · exact Or.inl h
    · right
      have hex : ∃ b ∈ B, b ≠ 0 := by
        by_contra hn
        push Not at hn
        exact h (bot_unique fun b hb => by rw [Submodule.mem_bot]; exact hn b hb)
      obtain ⟨b, hb, hb₀⟩ := hex
      apply top_unique
      intro c _
      have hc := B.smul_mem (c / b) hb
      simpa only [smul_eq_mul, div_mul_cancel₀ _ hb₀] using hc
  have hprod : W = I.prod B := by
    apply le_antisymm
    · intro v hv
      have hv₁ : v.1 ∈ I := by
        rcases hI with hI | hI
        · have hs : Function.Injective ((LinearMap.snd F U F).comp W.subtype) := by
            intro x y he
            apply Subtype.ext
            have hz : (x.val.1 - y.val.1, 0) ∈ W := by
              have hh := W.sub_mem x.property y.property
              change x.val.2 = y.val.2 at he
              simpa [Prod.sub_def, he] using hh
            have h := show x.val.1 - y.val.1 ∈ I from hz
            rw [hI, Submodule.mem_bot, sub_eq_zero] at h
            exact Prod.ext h he
          have hdW : Module.finrank F W ≤ 1 := by
            simpa using ((LinearMap.snd F U F).comp W.subtype).finrank_le_finrank_of_injective hs
          have hA₀ : A = ⊥ := hA.resolve_right fun h => by
            have hdA : Module.finrank F A ≤ Module.finrank F W :=
              Submodule.finrank_map_le _ _
            rw [h, finrank_top, hd] at hdA
            omega
          have hh : v.1 ∈ A := Submodule.mem_map.mpr ⟨v, hv, rfl⟩
          rw [hA₀, Submodule.mem_bot] at hh
          rw [hh]
          exact I.zero_mem
        · rw [hI]
          exact Submodule.mem_top
      refine ⟨hv₁, ?_⟩
      change (0, v.2) ∈ W
      simpa [Prod.sub_def] using W.sub_mem hv (show (v.1, 0) ∈ W from hv₁)
    · intro v hv
      have h := W.add_mem (show (v.1, 0) ∈ W from hv.1) (show (0, v.2) ∈ W from hv.2)
      simpa [Prod.add_def] using h
  rcases hI with hI | hI <;> rcases hB with hB | hB <;>
    simp [hprod, hI, hB]

/-- The irreducible-plane normal form gives at most one coordinate of each
codimension, and any supplied common exponent bound caps all four weights. -/
theorem split_projection_fiber_bound_of_irreducible_plane_line {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a r : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a) (J : Subgroup G)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (σ : J →* (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p))
    (τ : J →* (ZMod p) ≃ₗ[ZMod p] (ZMod p))
    (he : ∀ g : J, ∀ v, e (quotientModuleAction ρ L hL g.val v) = (σ g (e v).1, τ g (e v).2))
    (hirr : ∀ D : Submodule (ZMod p) (ZMod p × ZMod p), (∀ g u, u ∈ D → σ g u ∈ D) → D = ⊥ ∨ D = ⊤)
    (hr : ∀ z : SplitIntervalCoordinates Y ρ L, z.val.1 = J →
      splitCoordinateMultiplicity Y ρ L z ≤ p ^ r) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      ∑ i : Fin 4, p ^ min r i.val := by
  classical
  let F := ZMod p
  let U := F × F
  let A := U × F
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Fintype T := Fintype.ofFinite _
  let f := e.toLinearMap.comp L.mkQ
  have hf : Function.Surjective f := e.surjective.comp L.mkQ_surjective
  have hker : f.ker = L := by
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  let W (z : T) := z.val.val.2.map f
  have hW (z : T) : W z = ⊥ ∨ W z = (⊤ : Submodule F U).prod ⊥ ∨
      W z = (⊥ : Submodule F U).prod ⊤ ∨ W z = ⊤ := by
    apply invariant_submodule_eq_coordinate_of_irreducible_plane_line
      (by simp [Module.finrank_prod]) σ τ hirr
    intro g v hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    change (σ g (e (L.mkQ x)).1, τ g (e (L.mkQ x)).2) ∈ W z
    rw [← he, quotientModuleAction_mkQ]
    exact Submodule.mem_map.mpr ⟨_, z.val.property.2.2 g.val (z.property.symm ▸ g.property) x hx, rfl⟩
  have hA : Module.finrank F A = 3 := by simp [A, U, Module.finrank_prod]
  have hcodim (z : T) :
      Module.finrank F (V ⧸ z.val.val.2) + Module.finrank F (W z) = 3 := by
    have hcW : (W z).comap f = z.val.val.2 := by
      rw [Submodule.comap_map_eq, hker, sup_eq_left.mpr z.val.property.2.1]
    let m := (W z).mkQ.comp f
    have hm : m.ker = z.val.val.2 := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, hcW]
    have hq : Module.finrank F (V ⧸ z.val.val.2) = Module.finrank F (A ⧸ W z) :=
      ((Submodule.quotEquivOfEq _ _ hm.symm).trans
        (m.quotKerEquivOfSurjective ((W z).mkQ_surjective.comp hf))).finrank_eq
    rw [hq, ← hA]
    exact (W z).finrank_quotient_add_finrank
  have hpker : (⊤ : Submodule F U).prod (⊥ : Submodule F F) = (LinearMap.snd F U F).ker := by
    ext v
    change (v.1 ∈ (⊤ : Submodule F U) ∧ v.2 ∈ (⊥ : Submodule F F)) ↔ v.2 = 0
    simp only [Submodule.mem_bot, Submodule.mem_top, true_and]
  have hlker : (⊥ : Submodule F U).prod (⊤ : Submodule F F) = (LinearMap.fst F U F).ker := by
    ext v
    change (v.1 ∈ (⊥ : Submodule F U) ∧ v.2 ∈ (⊤ : Submodule F F)) ↔ v.1 = 0
    simp only [Submodule.mem_bot, Submodule.mem_top, and_true]
  have hplane : Module.finrank F ((⊤ : Submodule F U).prod (⊥ : Submodule F F)) = 2 := by
    rw [hpker, LinearMap.ker_snd, LinearMap.finrank_range_of_inj (f := LinearMap.inl F U F) LinearMap.inl_injective]
    simp [U, Module.finrank_prod]
  have hline : Module.finrank F ((⊥ : Submodule F U).prod (⊤ : Submodule F F)) = 1 := by
    rw [hlker, LinearMap.ker_fst, LinearMap.finrank_range_of_inj (f := LinearMap.inr F U F) LinearMap.inr_injective,
      Module.finrank_self]
  let k (z : T) : Fin 4 := ⟨Module.finrank F (V ⧸ z.val.val.2), by have h := hcodim z; omega⟩
  have hk : Function.Injective k := by
    intro x y heq
    have hxy := congrArg Fin.val heq
    have hx := hcodim x
    have hy := hcodim y
    have hdim : Module.finrank F (W x) = Module.finrank F (W y) := by
      change Module.finrank F (V ⧸ x.val.val.2) = Module.finrank F (V ⧸ y.val.val.2) at hxy
      omega
    let D (n : ℕ) : Submodule F A :=
      if n = 0 then ⊥ else if n = 1 then (⊥ : Submodule F U).prod ⊤
      else if n = 2 then (⊤ : Submodule F U).prod ⊥ else ⊤
    have hD (z : T) : D (Module.finrank F (W z)) = W z := by
      rcases hW z with h | h | h | h
      · rw [h, finrank_bot]
        rfl
      · rw [h]
        change D (Module.finrank F ((⊤ : Submodule F U).prod (⊥ : Submodule F F))) = _
        rw [hplane]
        rfl
      · rw [h]
        change D (Module.finrank F ((⊥ : Submodule F U).prod (⊤ : Submodule F F))) = _
        rw [hline]
        rfl
      · rw [h, finrank_top]
        change D (Module.finrank F A) = _
        rw [hA]
        rfl
    have hxyW : W x = W y := (hD x).symm.trans ((congrArg D hdim).trans (hD y))
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext (x.property.trans y.property.symm)
    have hcomap (z : T) : (W z).comap f = z.val.val.2 := by
      rw [Submodule.comap_map_eq, hker, sup_eq_left.mpr z.val.property.2.1]
    rw [← hcomap x, ← hcomap y, hxyW]
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
  change (∑ z : T, splitCoordinateMultiplicity Y ρ L z.val) ≤ _
  let w (i : Fin 4) := p ^ min r i.val
  have hw (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ w (k z) := by
    rcases le_total r (k z).val with h | h
    · simpa only [w, min_eq_left h] using hr z.val z.property
    · simpa only [w, min_eq_right h] using
        splitCoordinateMultiplicity_le_prime_pow_intersection_codimension Y ρ L z.val
  calc
    _ ≤ ∑ z : T, w (k z) := Finset.sum_le_sum (fun z _ => hw z)
    _ = ∑ z ∈ Finset.univ.image k, w z := by rw [Finset.sum_image hk.injOn]
    _ ≤ ∑ z : Fin 4, w z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Capping the four codimension weights at exponent two gives a sum
bounded by the ordinary subspace count of the three-space. -/
theorem sum_capped_codimension_weights_le_submodules_three {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = 3) :
    (∑ i : Fin 4, p ^ min 2 i.val) ≤ Nat.card (Submodule (ZMod p) V) := by
  refine le_trans ?_ (twice_projective_plane_add_two_le_card_submodules_finrank_three hd)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change p ^ min 2 0 + (p ^ min 2 1 + (p ^ min 2 2 + (p ^ min 2 3 + 0))) ≤ _
  norm_num
  omega

/-- If the complementary line is fixed, the irreducible-plane projection fiber
fits under the ordinary subspace count of the three-dimensional quotient. -/
theorem split_projection_fiber_le_submodules_of_irreducible_plane_fixed_line {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a) (J : Subgroup G)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (σ : J →* (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p))
    (he : ∀ g : J, ∀ v, e (quotientModuleAction ρ L hL g.val v) = (σ g (e v).1, (e v).2))
    (hirr : ∀ D : Submodule (ZMod p) (ZMod p × ZMod p),
      (∀ g u, u ∈ D → σ g u ∈ D) → D = ⊥ ∨ D = ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let α := saturatedProjectionAction ρ L J
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  have hML : M = L := le_antisymm
    (invariantSpan_le _ le_rfl (fun g : J => hL g.val)) (le_invariantSpan _ _)
  let t := Submodule.quotEquivOfEq M L hML
  let e' := t.trans e
  have he' (g : J) (v : V ⧸ M) : e' (α g v) = (σ g (e' v).1, (e' v).2) := by
    obtain ⟨x, rfl⟩ := M.mkQ_surjective v
    exact he g (L.mkQ x)
  let A := linear_fixed_submodule (⊤ : Subgroup J) α
  let f : F →ₗ[F] (V ⧸ M) := e'.symm.toLinearMap.comp (LinearMap.inr F (F × F) F)
  have hf : Function.Injective f := e'.symm.injective.comp LinearMap.inr_injective
  have hfA : f.range ≤ A := by
    rintro _ ⟨x, rfl⟩ g _
    apply e'.injective
    rw [he']
    change (σ g (e' (e'.symm (0, x))).1, (e' (e'.symm (0, x))).2) = e' (e'.symm (0, x))
    rw [e'.apply_symm_apply, map_zero]
  have hA : 1 ≤ Module.finrank F A := by
    rw [← Module.finrank_self F, ← LinearMap.finrank_range_of_inj hf]
    exact Submodule.finrank_mono hfA
  have hd : Module.finrank F (V ⧸ L) = 3 := by
    simpa [Module.finrank_prod] using e.finrank_eq
  have hdM : Module.finrank F (V ⧸ M) = 3 := t.finrank_eq.trans hd
  have hp := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hs := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ α hp)
  change Module.finrank F A + Module.finrank F (subgroup_average (⊤ : Subgroup J) α).ker = Module.finrank F (V ⧸ M) at hs
  rw [hdM] at hs
  have hb := split_projection_fiber_bound_of_irreducible_plane_line (r := 2) hc Y ρ L hL hi J e σ 1
        (fun g v => he g v) hirr (fun z hz => by
          have h : p ^ Module.finrank F (subgroup_average (⊤ : Subgroup J) α).ker ≤ p ^ 2 :=
            Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
          subst J
          exact (splitCoordinateMultiplicity_le_saturated_moving_power hG hc Y ρ L z).trans h)
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  exact hb.trans (sum_capped_codimension_weights_le_submodules_three hd)

/-- Even after enlarging the kernel intersection, the coordinate multiplicity
is at most the coefficient-prime power of the bottom fixed dimension. -/
theorem splitCoordinateMultiplicity_le_pow_bottom_fixed_finrank {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (z : SplitIntervalCoordinates Y ρ L) :
    splitCoordinateMultiplicity Y ρ L z ≤
      p ^ Module.finrank (ZMod p) (linear_fixed_submodule Y (quotientModuleAction ρ L hL)) := by
  let F := ZMod p
  let : Fintype Y := Fintype.ofFinite _
  let : Fintype z.val.1 := Fintype.ofFinite _
  let R := linear_fixed_submodule Y ρ ⊓ (subgroup_average z.val.1 ρ).ker
  let B := linear_fixed_submodule Y (quotientModuleAction ρ L hL)
  have hy := pgroup_subgroup_card_cast_ne_zero hG hc Y
  have hj := pgroup_subgroup_card_cast_ne_zero hG hc z.val.1
  rw [splitCoordinateMultiplicity_eq_pow_image Y ρ L z hy hj]
  change p ^ Module.finrank F (R.map z.val.2.mkQ) ≤ p ^ Module.finrank F B
  apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
  let f := L.mapQ z.val.2 LinearMap.id z.property.2.1
  have hf : z.val.2.mkQ = f.comp L.mkQ := rfl
  rw [hf, Submodule.map_comp]
  refine (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono ?_)
  rintro _ ⟨x, hx, rfl⟩ g hg
  rw [quotientModuleAction_mkQ, hx.1 g hg]

/-- A nontrivial bottom action on the coefficient quotient bounds every
fiber over an irreducible-plane projection by the central subspace count. -/
theorem split_projection_fiber_le_submodules_of_irreducible_plane_active_bottom {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a) (J : Subgroup G)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (σ : J →* (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p))
    (τ : J →* (ZMod p) ≃ₗ[ZMod p] (ZMod p))
    (he : ∀ g : J, ∀ v, e (quotientModuleAction ρ L hL g.val v) = (σ g (e v).1, τ g (e v).2))
    (hirr : ∀ D : Submodule (ZMod p) (ZMod p × ZMod p),
      (∀ g u, u ∈ D → σ g u ∈ D) → D = ⊥ ∨ D = ⊤)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let A := linear_fixed_submodule Y (quotientModuleAction ρ L hL)
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hd : Module.finrank F (V ⧸ L) = 3 := by
    simpa [Module.finrank_prod] using e.finrank_eq
  have hAne : A ≠ ⊤ := by
    intro ht
    apply hY
    ext y v
    have hv : v ∈ A := ht.symm ▸ Submodule.mem_top
    exact hv y.val y.property
  have hA : Module.finrank F A ≤ 2 := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hAne)
    rw [finrank_top, hd] at h
    change Module.finrank F A < 3 at h
    omega
  have hb := split_projection_fiber_bound_of_irreducible_plane_line (r := 2) hc Y ρ L hL hi J e σ τ
    he hirr (fun z _ => (splitCoordinateMultiplicity_le_pow_bottom_fixed_finrank hG hc Y ρ L hL z).trans
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hA))
  exact hb.trans (sum_capped_codimension_weights_le_submodules_three hd)

/-- If the bottom acts trivially, a plane with cyclic image and a scalar
complementary line give an exact-index comparison from two cyclic marks. -/
theorem split_prime_power_total_comparison_three_of_cyclic_plane_trivial_bottom
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hm : orderOf (p : ZMod q) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (σ : G →* (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p))
    [IsCyclic σ.range]
    (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (hσY : σ.comp Y.subtype = 1) (hχY : χ.comp Y.subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let U := F × F
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let I := {J : Subgroup G // Y ≤ J}
  let C := Nat.card (Submodule F Q)
  let R := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
  let R₂ := p ^ 2 + 1 + (p + 1) * p
  let n := R - C
  let s := 2 * R₂ - C
  let P (J : I) := χ.comp J.val.subtype ≠ 1
  let T (J : I) := σ.rangeRestrict.comp J.val.subtype ≠ 1
  let w (J : I) := C + @ite ℕ (P J) (Classical.propDecidable _) (n - s) 0 +
    @ite ℕ (T J) (Classical.propDecidable _) s 0
  let : Fintype I := Fintype.ofFinite _
  let : Finite σ.range := Finite.of_surjective σ.rangeRestrict σ.rangeRestrict_surjective
  have hd : Module.finrank F Q = 3 := by
    simpa [Module.finrank_prod] using e.finrank_eq
  have hσ (J : Subgroup G) : σ.rangeRestrict.comp J.subtype = 1 ↔ σ.comp J.subtype = 1 := by
    constructor <;> intro h <;> apply MonoidHom.ext <;> intro g
    · exact congrArg Subtype.val (DFunLike.congr_fun h g)
    · exact Subtype.ext (DFunLike.congr_fun h g)
  have hn : s ≤ n := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hR : 2 * R₂ ≤ R := by
      dsimp [R₂, R]
      nlinarith [Nat.mul_le_mul_right p hp]
    exact Nat.sub_le_sub_right hR C
  have hcnt := (split_interval_card_le_sum_of_projection_weights Y ρ L (fun g _ => hL g) w (by
    intro J
    let : Fintype (⊤ : Subgroup J.val) := Fintype.ofFinite _
    have hb := split_projection_fiber_bounds_by_fixed_rank_in_three hG hc Y ρ L (fun g _ => hL g) hi hd hm J.val
    dsimp only at hb
    have hfix := finrank_fixed_saturated_eq_of_invariant ρ L hL J.val
    let A := linear_fixed_submodule J.val β
    have hline (h : ¬ P J) : 1 ≤ Module.finrank F A := by
      let f : F →ₗ[F] Q := e.symm.toLinearMap.comp (LinearMap.inr F U F)
      have hf : Function.Injective f := e.symm.injective.comp LinearMap.inr_injective
      have hA : f.range ≤ A := by
        rintro _ ⟨x, rfl⟩ g hg
        apply e.injective
        change e (β g (e.symm (0, x))) = e (e.symm (0, x))
        rw [he, e.apply_symm_apply, map_zero]
        have hχ : χ g = 1 := DFunLike.congr_fun (not_not.mp h) (⟨g, hg⟩ : J.val)
        simp [hχ]
      rw [← Module.finrank_self F, ← LinearMap.finrank_range_of_inj hf]
      exact Submodule.finrank_mono hA
    have hplane (h : ¬ T J) : 2 ≤ Module.finrank F A := by
      let f : U →ₗ[F] Q := e.symm.toLinearMap.comp (LinearMap.inl F U F)
      have hf : Function.Injective f := e.symm.injective.comp LinearMap.inl_injective
      have hA : f.range ≤ A := by
        rintro _ ⟨x, rfl⟩ g hg
        apply e.injective
        change e (β g (e.symm (x, 0))) = e (e.symm (x, 0))
        rw [he, e.apply_symm_apply, mul_zero]
        have hσg : σ g = 1 := DFunLike.congr_fun ((hσ J.val).mp (not_not.mp h)) (⟨g, hg⟩ : J.val)
        rw [hσg]
        rfl
      have hdim : Module.finrank F U = 2 := by simp [U, Module.finrank_prod]
      rw [← hdim, ← LinearMap.finrank_range_of_inj hf]
      exact Submodule.finrank_mono hA
    dsimp only [w]
    by_cases hT : T J
    · rw [if_pos hT]
      by_cases hP : P J
      · rw [if_pos hP]
        have hJ : J.val ≤ linearSubspaceStabilizer ρ L := fun g _ => ⟨hL g, hL g⁻¹⟩
        have h := hb.1
        rw [if_pos hJ] at h
        exact h.trans (show max C R ≤ C + (n - s) + s by dsimp [n] at *; omega)
      · rw [if_neg hP, add_zero]
        exact (hb.2.1 (hfix.symm ▸ hline hP)).trans
          (show max C (2 * R₂) ≤ C + s by dsimp [s]; omega)
    · exact (hb.2.2 (hfix.symm ▸ hplane hT)).trans (by change C ≤ _; omega))).trans
      (sum_two_mark_weights_le_max P T n s C hn)
  by_cases hPT : Nat.card {J : I // P J} ≤ Nat.card {J : I // T J}
  · rw [max_eq_right hPT] at hcnt
    exact split_prime_power_total_comparison_three_of_cyclic_mark hG hc Y ρ L (fun g _ => hL g) hi
      hd hm σ.rangeRestrict ((hσ Y).mpr hσY) hcnt
  · rw [max_eq_left (le_of_not_ge hPT)] at hcnt
    exact split_prime_power_total_comparison_three_of_scalar_mark hG hc Y ρ L (fun g _ => hL g) hi
      hd hm χ hχY hcnt

/-- On an irreducible plane with commuting image, a subgroup either still
acts irreducibly or acts by scalar maps. -/
theorem irreducible_or_scalar_restriction_of_commuting_plane {G F U : Type*}
    [Group G] [Field F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (hd : Module.finrank F U = 2) (σ : G →* U ≃ₗ[F] U)
    (hcomm : ∀ g h, σ g * σ h = σ h * σ g)
    (hirr : ∀ D : Submodule F U, (∀ g v, v ∈ D → σ g v ∈ D) → D = ⊥ ∨ D = ⊤)
    (J : Subgroup G) :
    (∀ D : Submodule F U, (∀ g ∈ J, ∀ v ∈ D, σ g v ∈ D) → D = ⊥ ∨ D = ⊤) ∨
      (∀ j ∈ J, ∃ c : F, ∀ v, σ j v = c • v) := by
  classical
  by_cases h : ∀ D : Submodule F U, (∀ g ∈ J, ∀ v ∈ D, σ g v ∈ D) → D = ⊥ ∨ D = ⊤
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨D, hD, h0, h1⟩ := h
    have hdim : Module.finrank F D = 1 := by
      have hpos := Nat.pos_iff_ne_zero.mpr (fun hz => h0 (Submodule.finrank_eq_zero.mp hz))
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h1)
      rw [finrank_top, hd] at hlt
      omega
    obtain ⟨v, hv, hv₀⟩ := D.ne_bot_iff.mp h0
    intro j hj
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : D)
      (by intro he; exact hv₀ (congrArg Subtype.val he))).mp hdim (⟨σ j v, hD j hj v hv⟩ : D)
    let E := ((σ j).toLinearMap - c • LinearMap.id).ker
    have hvE : v ∈ E := by
      change σ j v - c • v = 0
      exact sub_eq_zero.mpr (congrArg Subtype.val hc).symm
    have hE (g v) (hv : v ∈ E) : σ g v ∈ E := by
      change σ j v - c • v = 0 at hv
      change σ j (σ g v) - c • σ g v = 0
      have h := DFunLike.congr_fun (hcomm j g) v
      change σ j (σ g v) = σ g (σ j v) at h
      rw [h, sub_eq_zero.mp hv, map_smul, sub_self]
    have hEt : E = ⊤ := (hirr E hE).resolve_left fun he => by
      rw [he, Submodule.mem_bot] at hvE
      exact hv₀ hvE
    refine ⟨c, fun x => ?_⟩
    have hx : x ∈ E := hEt.symm ▸ Submodule.mem_top
    change σ j x - c • x = 0 at hx
    exact sub_eq_zero.mp hx

/-- A subspace stable under distinct scalar maps on two blocks is the
product of its intersections with the blocks. -/
theorem submodule_eq_prod_of_invariant_distinct_block_scalars {F U W : Type*}
    [Field F] [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    (D : Submodule F (U × W)) {c d : F} (hcd : c ≠ d)
    (hD : ∀ v ∈ D, (c • v.1, d • v.2) ∈ D) :
    D = (D.comap (LinearMap.inl F U W)).prod (D.comap (LinearMap.inr F U W)) := by
  apply le_antisymm
  · intro v hv
    have hsub := D.sub_mem (hD v hv) (D.smul_mem d hv)
    change (c • v.1 - d • v.1, d • v.2 - d • v.2) ∈ D at hsub
    rw [← sub_smul, sub_self] at hsub
    have hx := D.smul_mem (c - d)⁻¹ hsub
    change ((c - d)⁻¹ • ((c - d) • v.1), (c - d)⁻¹ • (0 : W)) ∈ D at hx
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcd), one_smul, smul_zero] at hx
    refine ⟨hx, ?_⟩
    change (0, v.2) ∈ D
    simpa [Prod.sub_def] using D.sub_mem hv hx
  · intro v hv
    have h := D.add_mem (show (v.1, 0) ∈ D from hv.1) (show (0, v.2) ∈ D from hv.2)
    simpa [Prod.add_def] using h

/-- If the kernel intersection absorbs the entire bottom-fixed quotient
space, the corresponding multiplicity is one. -/
theorem splitCoordinateMultiplicity_eq_one_of_bottom_fixed_le_intersection_image {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (z : SplitIntervalCoordinates Y ρ L)
    (hfix : linear_fixed_submodule Y (quotientModuleAction ρ L hL) ≤ z.val.2.map L.mkQ) :
    splitCoordinateMultiplicity Y ρ L z = 1 := by
  let : Fintype Y := Fintype.ofFinite _
  let : Fintype z.val.1 := Fintype.ofFinite _
  let R := linear_fixed_submodule Y ρ ⊓ (subgroup_average z.val.1 ρ).ker
  have hRD : R ≤ z.val.2 := by
    intro x hx
    have hh : L.mkQ x ∈ linear_fixed_submodule Y (quotientModuleAction ρ L hL) := by
      intro g hg
      rw [quotientModuleAction_mkQ, hx.1 g hg]
    have h := hfix hh
    change x ∈ (z.val.2.map L.mkQ).comap L.mkQ at h
    rwa [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr z.property.2.1] at h
  rw [splitCoordinateMultiplicity_eq_pow Y ρ L z
    (pgroup_subgroup_card_cast_ne_zero hG hc Y) (pgroup_subgroup_card_cast_ne_zero hG hc z.val.1)]
  change p ^ (Module.finrank (ZMod p) R - Module.finrank (ZMod p) ↥(z.val.2 ⊓ R)) = 1
  rw [inf_eq_right.mpr hRD, Nat.sub_self, pow_zero]

/-- When each invariant intersection splits and the bottom-fixed quotient
space lies on the line, all projections fit the central count. -/
private theorem split_prime_power_total_comparison_three_of_bottom_fixed_on_split_line
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (hv : ∀ v ∈ linear_fixed_submodule Y (quotientModuleAction ρ L hL), (e v).1 = 0)
    (hsep : ∀ D : Submodule (ZMod p) V, (∀ g ∈ Y, ∀ v ∈ D, ρ g v ∈ D) →
      let F := ZMod p
      let U := F × F
      let W := D.map (e.toLinearMap.comp L.mkQ)
      W = (W.comap (LinearMap.inl F U F)).prod (W.comap (LinearMap.inr F U F))) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let U := F × F
  let Q := V ⧸ L
  let C := Nat.card (Submodule F Q)
  let A := linear_fixed_submodule Y (quotientModuleAction ρ L hL)
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hd : Module.finrank F Q = 3 := by simpa [Module.finrank_prod] using e.finrank_eq
  let g : A →ₗ[F] F := (LinearMap.snd F U F).comp (e.toLinearMap.comp A.subtype)
  have hg : Function.Injective g := fun x z h =>
    Subtype.ext (e.injective (Prod.ext ((hv x x.property).trans (hv z z.property).symm) h))
  have hr : Module.finrank F A ≤ 1 := by
    simpa using g.finrank_le_finrank_of_injective hg
  have hproj (J : Subgroup G) :
      let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤ C := by
    let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
    let : Fintype T := Fintype.ofFinite _
    let f := e.toLinearMap.comp L.mkQ
    have hker : f.ker = L := by
      rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
    let W (z : T) := z.val.val.2.map f
    let S (z : T) := (W z).comap (LinearMap.inl F U F)
    let B (z : T) := (W z).comap (LinearMap.inr F U F)
    have hW (z : T) : W z = (S z).prod (B z) :=
      hsep z.val.val.2 (fun g hg => z.val.property.2.2 g (z.val.property.1 hg))
    have hB (z : T) : B z = ⊥ ∨ B z = ⊤ := by
      by_cases h : B z = ⊥
      · exact Or.inl h
      · right
        obtain ⟨b, hb, hb₀⟩ := (B z).ne_bot_iff.mp h
        apply top_unique
        intro x _
        have hh := (B z).smul_mem (x / b) hb
        simpa only [smul_eq_mul, div_mul_cancel₀ _ hb₀] using hh
    let b (z : T) : Submodule F U × Bool := (S z, decide (B z = ⊤))
    have hb : Function.Injective b := by
      intro x z hh
      have hS : S x = S z := congrArg Prod.fst hh
      have hB' : B x = B z := by
        have htop : B x = ⊤ ↔ B z = ⊤ := decide_eq_decide.mp (congrArg Prod.snd hh)
        by_cases hx : B x = ⊤
        · exact hx.trans (htop.mp hx).symm
        · exact ((hB x).resolve_right hx).trans ((hB z).resolve_right (hx ∘ htop.mpr)).symm
      have hW' : W x = W z := by rw [hW x, hW z, hS, hB']
      have hcomap (x : T) : (W x).comap f = x.val.val.2 := by
        rw [Submodule.comap_map_eq, hker, sup_eq_left.mpr x.val.property.2.1]
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext (x.property.trans z.property.symm)
      rw [← hcomap x, ← hcomap z, hW']
    let w (z : Submodule F U × Bool) : ℕ := if z.2 then 1 else p
    have hw (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ w (b z) := by
      by_cases ht : B z = ⊤
      · have hab : A ≤ z.val.val.2.map L.mkQ := by
          intro v hvA
          have hmem : e v ∈ W z := by
            rw [hW z, ht]
            exact ⟨hv v hvA ▸ (S z).zero_mem, Submodule.mem_top⟩
          obtain ⟨x, hx, heq⟩ := Submodule.mem_map.mp hmem
          exact Submodule.mem_map.mpr ⟨x, hx, e.injective heq⟩
        simpa only [w, b, ht, decide_true, if_true] using
          (splitCoordinateMultiplicity_eq_one_of_bottom_fixed_le_intersection_image hG hc Y ρ L hL z.val hab).le
      · simpa only [w, b, ht, decide_false, Bool.false_eq_true, if_false, pow_one] using
          (splitCoordinateMultiplicity_le_pow_bottom_fixed_finrank hG hc Y ρ L hL z.val).trans
            (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hr)
    let : Fintype (Submodule F U) := Fintype.ofFinite _
    dsimp only
    rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
    change (∑ z : T, splitCoordinateMultiplicity Y ρ L z.val) ≤ C
    calc
      _ ≤ ∑ z : T, w (b z) := Finset.sum_le_sum (fun z _ => hw z)
      _ = ∑ z ∈ Finset.univ.image b, w z := by rw [Finset.sum_image hb.injOn]
      _ ≤ ∑ z : Submodule F U × Bool, w z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = Nat.card (Submodule F U) * (p + 1) := by
        rw [← Finset.univ_product_univ, Finset.sum_product]
        simp [w, Nat.card_eq_fintype_card, add_comm]
      _ ≤ (p + 3) * (p + 1) := Nat.mul_le_mul_right _
        (card_submodule_le_prime_add_three_of_finrank_le_two (by change Module.finrank F U ≤ 2; simp [U, Module.finrank_prod]))
      _ ≤ C := by
        refine le_trans ?_ (twice_projective_plane_add_two_le_card_submodules_finrank_three hd)
        nlinarith [sq_nonneg ((p : ℤ) - 1)]
  refine ⟨Multiplicative Q × Multiplicative (Fin a → ZMod q), inferInstance,
    split_prime_power_total_comparison_of_count_bound Y ρ L (fun g _ => hL g) hi ?_⟩
  let I := {J : Subgroup G // Y ≤ J}
  let : Fintype I := Fintype.ofFinite _
  exact (split_interval_card_le_sum_of_projection_weights Y ρ L (fun g _ => hL g)
    (fun _ : I => C) (fun J => hproj J.val)).trans_eq (by simp [C, Q, F, Nat.card_eq_fintype_card])

/-- A bottom element that acts as a nontrivial scalar on the plane and
fixes the complementary line forces every projection to fit the central count. -/
theorem split_prime_power_total_comparison_three_of_bottom_plane_scalar
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (y : Y) (c : ZMod p) (hc₁ : c ≠ 1)
    (he : ∀ v, e (quotientModuleAction ρ L hL y.val v) = (c • (e v).1, (e v).2)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let U := F × F
  let A := linear_fixed_submodule Y (quotientModuleAction ρ L hL)
  have hv (v : V ⧸ L) (h : v ∈ A) : (e v).1 = 0 := by
    have hh := congrArg Prod.fst ((he v).symm.trans (congrArg e (h y.val y.property)))
    change c • (e v).1 = (e v).1 at hh
    have hz : (c - 1) • (e v).1 = 0 := by rw [sub_smul, one_smul, hh, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc₁)
  refine split_prime_power_total_comparison_three_of_bottom_fixed_on_split_line hG hc Y ρ L hL hi e hv ?_
  intro D hD
  let f := e.toLinearMap.comp L.mkQ
  let W := D.map f
  change W = (W.comap (LinearMap.inl F U F)).prod (W.comap (LinearMap.inr F U F))
  apply submodule_eq_prod_of_invariant_distinct_block_scalars (c := c) (d := 1) _ hc₁
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
  change (c • (e (L.mkQ x)).1, (1 : F) • (e (L.mkQ x)).2) ∈ W
  rw [one_smul, ← he, quotientModuleAction_mkQ]
  exact Submodule.mem_map.mpr ⟨_, hD y.val y.property x hx, rfl⟩

/-- A nontrivial restriction of a commuting irreducible binary action
contains a nontrivial scalar involution. -/
theorem exists_nontrivial_scalar_of_active_binary_commuting_irreducible {G F U : Type*}
    [Group G] [Field F] [AddCommGroup U] [Module F U]
    (hG : IsPGroup 2 G) (σ : G →* U ≃ₗ[F] U)
    (hcomm : ∀ g h, σ g * σ h = σ h * σ g)
    (hirr : ∀ D : Submodule F U, (∀ g v, v ∈ D → σ g v ∈ D) → D = ⊥ ∨ D = ⊤)
    (Y : Subgroup G) (hY : σ.comp Y.subtype ≠ 1) :
    ∃ (y : Y) (c : F), c ≠ 1 ∧ ∀ v, σ y.val v = c • v := by
  classical
  let ρ := σ.comp Y.subtype
  have hρ : ∃ y : Y, ρ y ≠ 1 := by
    by_contra hn
    push Not at hn
    exact hY (MonoidHom.ext hn)
  obtain ⟨y, hy⟩ := hρ
  let H := ρ.range
  have hH := (hG.to_subgroup Y).of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  let z : H := ρ.rangeRestrict y
  have hz : z ≠ 1 := fun h => hy (congrArg Subtype.val h)
  obtain ⟨k, hk⟩ := hH.exists_orderOf_eq_pow z
  cases k with
  | zero => exact (hz (orderOf_eq_one_iff.mp hk)).elim
  | succ k =>
    let t := z ^ (2 ^ k)
    have hts : t ^ 2 = 1 := by
      rw [show t = z ^ (2 ^ k) from rfl, ← pow_mul, ← pow_succ, ← hk]
      exact pow_orderOf_eq_one _
    have ht : t ≠ 1 := by
      intro hh
      have hh' : orderOf z ∣ 2 ^ k := orderOf_dvd_iff_pow_eq_one.mpr hh
      have hle := Nat.le_of_dvd (by positivity) hh'
      rw [hk, pow_succ] at hle
      have hp : 0 < (2 : ℕ) ^ k := by positivity
      omega
    obtain ⟨y', hy'⟩ := ρ.rangeRestrict_surjective t
    have hs : σ y'.val * σ y'.val = 1 := by
      have h := congrArg Subtype.val hts
      rw [← hy', pow_two] at h
      exact h
    have hne : σ y'.val ≠ 1 := by
      intro h
      exact ht (hy'.symm.trans (Subtype.ext h))
    have hx : ∃ v, σ y'.val v ≠ v := by
      by_contra hn
      push Not at hn
      exact hne (LinearEquiv.ext hn)
    obtain ⟨v, hv⟩ := hx
    let D := ((σ y'.val).toLinearMap + LinearMap.id).ker
    have hD (g x) (hx : x ∈ D) : σ g x ∈ D := by
      change σ y'.val x + x = 0 at hx
      change σ y'.val (σ g x) + σ g x = 0
      have hh := DFunLike.congr_fun (hcomm y'.val g) x
      change σ y'.val (σ g x) = σ g (σ y'.val x) at hh
      rw [hh, ← map_add, hx, map_zero]
    have hvD : σ y'.val v - v ∈ D := by
      change σ y'.val (σ y'.val v - v) + (σ y'.val v - v) = 0
      have h := DFunLike.congr_fun hs v
      change σ y'.val (σ y'.val v) = v at h
      rw [map_sub, h, ← neg_sub, neg_add_cancel]
    have hDt := (hirr D hD).resolve_left fun h => by
      rw [h, Submodule.mem_bot] at hvD
      exact hv (sub_eq_zero.mp hvD)
    have he (x : U) : σ y'.val x = (-1 : F) • x := by
      have h : x ∈ D := hDt.symm ▸ Submodule.mem_top
      change σ y'.val x + x = 0 at h
      exact (eq_neg_of_add_eq_zero_left h).trans (neg_one_smul F x).symm
    refine ⟨y', -1, ?_, he⟩
    intro h
    apply hne
    ext x
    rw [he, h, one_smul]
    rfl

/-- For an irreducible plane of commuting binary image, a nontrivial
bottom action on the plane gives the exact-index comparison. -/
theorem split_prime_power_total_comparison_three_of_binary_commuting_plane_active_bottom_plane
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ a)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (σ : G →* (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p))
    (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (hcomm : ∀ g h, σ g * σ h = σ h * σ g)
    (hirr : ∀ D : Submodule (ZMod p) (ZMod p × ZMod p),
      (∀ g v, v ∈ D → σ g v ∈ D) → D = ⊥ ∨ D = ⊤)
    (hσY : σ.comp Y.subtype ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨y, c, hc₁, hs⟩ :=
    exists_nontrivial_scalar_of_active_binary_commuting_irreducible hG σ hcomm hirr Y hσY
  by_cases hχY : χ.comp Y.subtype = 1
  · have hy : χ y.val = 1 := DFunLike.congr_fun hχY y
    apply split_prime_power_total_comparison_three_of_bottom_plane_scalar hG hc Y ρ L hL hi e y c hc₁
    intro v
    rw [he, hs, hy]
    simp
  · have hA : linear_fixed_submodule Y (quotientModuleAction ρ L hL) = ⊥ := by
      apply bot_unique
      intro v hv
      have hh := congrArg Prod.fst ((he y.val v).symm.trans (congrArg e (hv y.val y.property)))
      change σ y.val (e v).1 = (e v).1 at hh
      rw [hs] at hh
      have hz : (c - 1) • (e v).1 = 0 := by rw [sub_smul, one_smul, hh, sub_self]
      have hfst := (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc₁)
      have hsnd : (e v).2 = 0 := by
        have h := (mem_scalar_fixed_line_iff χ Y (e v).2).mpr fun g hg =>
          congrArg Prod.snd ((he g v).symm.trans (congrArg e (hv g hg)))
        rwa [if_neg hχY, Submodule.mem_bot] at h
      rw [Submodule.mem_bot]
      apply e.injective
      rw [map_zero]
      exact Prod.ext hfst hsnd
    exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod 2), inferInstance,
      split_prime_power_total_comparison_of_invariant_fixed_eq_bot hG hc Y ρ L hL hi hA⟩

/-- An equivariant surjection induces a fixed-space equivalence when its
kernel contains no nonzero vector fixed by the subgroup. -/
theorem finrank_fixed_eq_of_equivariant_surjective_of_injective_on_fixed
    {G F V W : Type*} [Group G] [Field F] [AddCommGroup V] [AddCommGroup W]
    [Module F V] [Module F W]
    (Y : Subgroup G) [Fintype Y] (hy : (Fintype.card Y : F) ≠ 0)
    (ρ : G →* V ≃ₗ[F] V) (σ : G →* W ≃ₗ[F] W) (f : V →ₗ[F] W)
    (hf : Function.Surjective f) (he : ∀ g v, f (ρ g v) = σ g (f v))
    (hk : ∀ v ∈ linear_fixed_submodule Y ρ, f v = 0 → v = 0) :
    Module.finrank F (linear_fixed_submodule Y ρ) =
      Module.finrank F (linear_fixed_submodule Y σ) := by
  let A := linear_fixed_submodule Y ρ
  let B := linear_fixed_submodule Y σ
  have hAB : A ≤ B.comap f := by
    intro x hx g hg
    change σ g (f x) = f x
    rw [← he, hx g hg]
  let t : A →ₗ[F] B := f.restrict (fun x hx => hAB hx)
  have ht : Function.Injective t := by
    intro x y heq
    apply Subtype.ext
    have hh := congrArg Subtype.val heq
    change f x.val = f y.val at hh
    exact sub_eq_zero.mp (hk _ (A.sub_mem x.property y.property)
      (by rw [map_sub, hh, sub_self]))
  have hsurj : Function.Surjective t := by
    intro w
    obtain ⟨v, hv⟩ := hf w.val
    refine ⟨⟨subgroup_average Y ρ v, fun g hg => subgroup_average_fixed Y ρ v ⟨g, hg⟩⟩, ?_⟩
    apply Subtype.ext
    change f (subgroup_average Y ρ v) = w.val
    have h : f (subgroup_average Y ρ v) = subgroup_average Y σ (f v) := by
      rw [subgroup_average_apply, subgroup_average_apply, map_smul, map_sum]
      simp only [he]
    rw [h, hv]
    exact subgroup_average_eq_self_of_fixed Y σ hy w.val (fun g => w.property g.val g.property)
  exact (LinearEquiv.ofBijective t ⟨ht, hsurj⟩).finrank_eq

/-- A quotient map with no bottom-fixed kernel preserves the multiplicity
attached to the relative fixed-space quotient. -/
theorem relative_fixed_quotient_card_eq_of_equivariant_surjective_of_injective_on_fixed
    {G F V W : Type*} [Group G] [Field F] [AddCommGroup V] [AddCommGroup W]
    [Module F V] [Module F W] [Finite V] [Finite W]
    (Y : Subgroup G) [Fintype Y] [Fintype (⊤ : Subgroup G)]
    (hy : (Fintype.card Y : F) ≠ 0) (hg : (Fintype.card (⊤ : Subgroup G) : F) ≠ 0)
    (ρ : G →* V ≃ₗ[F] V) (σ : G →* W ≃ₗ[F] W) (f : V →ₗ[F] W)
    (hf : Function.Surjective f) (he : ∀ g v, f (ρ g v) = σ g (f v))
    (hk : ∀ v ∈ linear_fixed_submodule Y ρ, f v = 0 → v = 0)
    {p : ℕ} [Fact p.Prime] (hF : Nat.card F = p) :
    let A := linear_fixed_submodule Y ρ
    let B := linear_fixed_submodule Y σ
    Nat.card (A ⧸ (linear_fixed_submodule ⊤ ρ).comap A.subtype) =
      Nat.card (B ⧸ (linear_fixed_submodule ⊤ σ).comap B.subtype) := by
  let A := linear_fixed_submodule Y ρ
  let B := linear_fixed_submodule Y σ
  let C := linear_fixed_submodule ⊤ ρ
  let D := linear_fixed_submodule ⊤ σ
  let M := C.comap A.subtype
  let N := D.comap B.subtype
  have hA := finrank_fixed_eq_of_equivariant_surjective_of_injective_on_fixed Y hy ρ σ f hf he hk
  have hC := finrank_fixed_eq_of_equivariant_surjective_of_injective_on_fixed ⊤ hg ρ σ f hf he
    (fun v hv => hk v (fun g hg' => hv g (Subgroup.mem_top g)))
  have hM : Module.finrank F M = Module.finrank F C :=
    (Submodule.comapSubtypeEquivOfLe (show C ≤ A from fun v hv g _ => hv g (Subgroup.mem_top g))).finrank_eq
  have hN : Module.finrank F N = Module.finrank F D :=
    (Submodule.comapSubtypeEquivOfLe (show D ≤ B from fun v hv g _ => hv g (Subgroup.mem_top g))).finrank_eq
  have h1 := M.finrank_quotient_add_finrank
  have h2 := N.finrank_quotient_add_finrank
  change Module.finrank F A = Module.finrank F B at hA
  change Module.finrank F C = Module.finrank F D at hC
  have hdim : Module.finrank F (A ⧸ M) = Module.finrank F (B ⧸ N) := by omega
  let : Finite F := Nat.finite_of_card_ne_zero (hF ▸ (Fact.out : p.Prime).ne_zero)
  let : Fintype F := Fintype.ofFinite _
  let : Finite (A ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype (A ⧸ M) := Fintype.ofFinite _
  let : Finite (B ⧸ N) := Finite.of_surjective N.mkQ N.mkQ_surjective
  let : Fintype (B ⧸ N) := Fintype.ofFinite _
  change Nat.card (A ⧸ M) = Nat.card (B ⧸ N)
  rw [Nat.card_eq_fintype_card (α := A ⧸ M), Nat.card_eq_fintype_card (α := B ⧸ N),
    Module.card_eq_pow_finrank (K := F) (V := A ⧸ M), Module.card_eq_pow_finrank (K := F) (V := B ⧸ N), hdim]

/-- For a block action with a bottom element acting only on the line,
the three-space interval has at most twice as many subgroups as the plane interval. -/
theorem split_interval_card_le_twice_plane_of_bottom_line_scalar
    {G V U : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    [AddCommGroup U] [Finite U] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    [Module (ZMod p) V] [Module (ZMod p) U]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (U × ZMod p))
    (σ : G →* U ≃ₗ[ZMod p] U) (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (y : Y) (hy : σ y.val = 1) (hχ : χ y.val ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let E' := Multiplicative U ⋊[linearActionMulAut σ] G
    let B' := splitCoordinateSubgroup Y σ ⊥ (fun _ _ _ hv => by rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero])
    Nat.card {K : Subgroup E // B ≤ K} ≤ 2 * Nat.card {K : Subgroup E' // B' ≤ K} := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let E' := Multiplicative U ⋊[linearActionMulAut σ] G
  let h0 : ∀ g ∈ Y, ∀ v ∈ (⊥ : Submodule F U), σ g v ∈ (⊥ : Submodule F U) := by
    intro g _ v hv
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  let B0 := splitCoordinateSubgroup Y σ ⊥ h0
  let B1 := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite E' := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype {K : Subgroup E // B1 ≤ K} := Fintype.ofFinite _
  let : Fintype {K : Subgroup E' // B0 ≤ K} := Fintype.ofFinite _
  let T := SplitIntervalCoordinates Y ρ L
  let T' := SplitIntervalCoordinates Y σ (⊥ : Submodule F U)
  let : Fintype T := Fintype.ofFinite _
  let : Fintype T' := Fintype.ofFinite _
  let f := e.toLinearMap.comp L.mkQ
  let g := (LinearMap.fst F U F).comp f
  have hf : Function.Surjective f := e.surjective.comp L.mkQ_surjective
  have hg : Function.Surjective g := fun u => by
    obtain ⟨x, hx⟩ := hf (u, 0)
    exact ⟨x, congrArg Prod.fst hx⟩
  have hker : f.ker = L := by
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  have he' (j : G) (x : V) :
      f (ρ j x) = (σ j (f x).1, (χ j : F) * (f x).2) := by
    simpa only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, quotientModuleAction_mkQ] using he j (L.mkQ x)
  let W (z : T) := z.val.2.map f
  let S (z : T) := z.val.2.map g
  let B (z : T) := (W z).comap (LinearMap.inr F U F)
  have hc' : (χ y.val : F) ≠ 1 := fun h => hχ (Units.ext h)
  have hW (z : T) : W z = ((W z).comap (LinearMap.inl F U F)).prod (B z) := by
    apply submodule_eq_prod_of_invariant_distinct_block_scalars
      (c := (1 : F)) (d := (χ y.val : F)) _ hc'.symm
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    refine Submodule.mem_map.mpr ⟨ρ y.val x, z.property.2.2 y.val (z.property.1 y.property) x hx, ?_⟩
    rw [he', hy, one_smul]
    rfl
  have hWS (z : T) : W z = (S z).prod (B z) := by
    have hh : S z = (W z).comap (LinearMap.inl F U F) := by
      apply le_antisymm
      · intro u hu
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
        have hxW : f x ∈ W z := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
        rw [hW z] at hxW
        exact hxW.1
      · intro u hu
        obtain ⟨x, hx, heq⟩ := Submodule.mem_map.mp (show (u, 0) ∈ W z from hu)
        exact Submodule.mem_map.mpr ⟨x, hx, congrArg Prod.fst heq⟩
    rw [hh]
    exact hW z
  have hB (z : T) : B z = ⊥ ∨ B z = ⊤ := by
    by_cases h : B z = ⊥
    · exact Or.inl h
    · right
      obtain ⟨b, hb, hb₀⟩ := (B z).ne_bot_iff.mp h
      apply top_unique
      intro x _
      simpa only [smul_eq_mul, div_mul_cancel₀ _ hb₀] using (B z).smul_mem (x / b) hb
  let toPlane (z : T) : T' :=
    ⟨(z.val.1, S z), z.property.1, bot_le, fun j hj u hu => by
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
      exact Submodule.mem_map.mpr ⟨ρ j x, z.property.2.2 j hj x hx, congrArg Prod.fst (he' j x)⟩⟩
  let t (z : T) := (toPlane z, decide (B z = ⊤))
  have ht : Function.Injective t := by
    intro x z hh
    have hS : S x = S z := congrArg (fun w : T' × Bool => w.1.val.2) hh
    have hB' : B x = B z := by
      have htop : B x = ⊤ ↔ B z = ⊤ := decide_eq_decide.mp (congrArg Prod.snd hh)
      by_cases hx : B x = ⊤
      · exact hx.trans (htop.mp hx).symm
      · exact ((hB x).resolve_right hx).trans ((hB z).resolve_right (hx ∘ htop.mpr)).symm
    have hcomap (z : T) : (W z).comap f = z.val.2 := by
      rw [Submodule.comap_map_eq, hker, sup_eq_left.mpr z.property.2.1]
    have hW' : W x = W z := by rw [hWS x, hWS z, hS, hB']
    apply Subtype.ext
    have hJ : x.val.1 = z.val.1 := congrArg (fun w : T' × Bool => w.1.val.1) hh
    apply Prod.ext hJ
    rw [← hcomap x, ← hcomap z, hW']
  have hm (z : T) :
      splitCoordinateMultiplicity Y ρ L z = splitCoordinateMultiplicity Y σ ⊥ (toPlane z) := by
    let J := z.val.1
    let D := z.val.2
    let P := Y.subgroupOf J
    let α := quotientModuleAction (ρ.comp J.subtype) D (fun j => z.property.2.2 j.val j.property)
    let β := quotientModuleAction (σ.comp J.subtype) (S z) (fun j => (toPlane z).property.2.2 j.val j.property)
    let m := D.mapQ (S z) g (fun x hx => Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    let : Fintype P := Fintype.ofFinite _
    let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
    let : Finite (U ⧸ S z) := Finite.of_surjective (S z).mkQ (S z).mkQ_surjective
    have hms : Function.Surjective m := by
      intro w
      obtain ⟨u, rfl⟩ := (S z).mkQ_surjective w
      obtain ⟨x, rfl⟩ := hg u
      exact ⟨D.mkQ x, rfl⟩
    have hme (j : J) (v : V ⧸ D) : m (α j v) = β j (m v) := by
      obtain ⟨x, rfl⟩ := D.mkQ_surjective v
      change (S z).mkQ (g (ρ j.val x)) = (S z).mkQ (σ j.val (g x))
      exact congrArg (S z).mkQ (congrArg Prod.fst (he' j.val x))
    have hmk (v : V ⧸ D) (hv : v ∈ linear_fixed_submodule P α) (hmv : m v = 0) : v = 0 := by
      obtain ⟨x, rfl⟩ := D.mkQ_surjective v
      have hx₁ : (f x).1 ∈ S z := (Submodule.Quotient.mk_eq_zero _).mp hmv
      have heq := hv ⟨y.val, z.property.1 y.property⟩ y.property
      change D.mkQ (ρ y.val x) = D.mkQ x at heq
      have hxD : ρ y.val x - x ∈ D := (Submodule.Quotient.mk_eq_zero _).mp (by change D.mkQ _ = 0; rw [map_sub, heq, sub_self])
      have hh : f (ρ y.val x - x) ∈ W z := Submodule.mem_map.mpr ⟨_, hxD, rfl⟩
      rw [map_sub, he', hy, hWS z] at hh
      have hx₂ : ((χ y.val : F) - 1) * (f x).2 ∈ B z := by
        rw [sub_mul, one_mul]
        exact hh.2
      have hx₂' := (B z).smul_mem (((χ y.val : F) - 1)⁻¹) hx₂
      rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hc'), one_mul] at hx₂'
      have hmem : f x ∈ W z := hWS z ▸ ⟨hx₁, hx₂'⟩
      change x ∈ (W z).comap f at hmem
      rw [Submodule.comap_map_eq, hker, sup_eq_left.mpr z.property.2.1] at hmem
      exact (Submodule.Quotient.mk_eq_zero _).mpr hmem
    exact relative_fixed_quotient_card_eq_of_equivariant_surjective_of_injective_on_fixed P
      (pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc P)
      (pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc ⊤) α β m hms hme hmk
      (by rw [Nat.card_eq_fintype_card (α := F), ZMod.card])
  have hs₁ := splitInterval_weighted_sum Y ρ L (fun g _ => hL g)
    (relIndex_cast_ne_zero_of_coprime_prime_power Y hi hc) (fun _ => 1)
  have hs₂ := splitInterval_weighted_sum Y σ ⊥ h0
    (relIndex_cast_ne_zero_of_coprime_prime_power Y hi hc) (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one, ← Nat.card_eq_fintype_card, Nat.cast_id] at hs₁ hs₂
  change Nat.card {K : Subgroup E // B1 ≤ K} ≤ 2 * Nat.card {K : Subgroup E' // B0 ≤ K}
  rw [hs₁, hs₂]
  let w (z : T' × Bool) := splitCoordinateMultiplicity Y σ ⊥ z.1
  calc
    _ = ∑ z : T, w (t z) := Finset.sum_congr rfl (fun z _ => hm z)
    _ = ∑ z ∈ Finset.univ.image t, w z := by rw [Finset.sum_image ht.injOn]
    _ ≤ ∑ z : T' × Bool, w z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
      simp [w]
      rfl

/-- A nontrivial bottom scalar on the complementary line allows the
binary plane comparison to lift by adjoining a central factor of order p. -/
theorem split_prime_power_total_comparison_three_of_binary_bottom_line_scalar
    {G V U : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    [AddCommGroup U] [Finite U] {p a : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] [Module (ZMod p) U]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ a)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (U × ZMod p))
    (hU : Module.finrank (ZMod p) U = 2) (hm : orderOf (p : ZMod 2) = 1)
    (σ : G →* U ≃ₗ[ZMod p] U) (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (y : Y) (hy : σ y.val = 1) (hχ : χ y.val ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let E' := Multiplicative U ⋊[linearActionMulAut σ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let h0 : ∀ g, ∀ v ∈ (⊥ : Submodule F U), σ g v ∈ (⊥ : Submodule F U) := by
    intro g v hv
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  let B' := splitCoordinateSubgroup Y σ ⊥ (fun g _ => h0 g)
  have hU' : Module.finrank F (U ⧸ (⊥ : Submodule F U)) = 2 :=
    ((⊥ : Submodule F U).quotEquivOfEqBot rfl).finrank_eq.trans hU
  obtain ⟨D, _, hD, hcount⟩ :=
    split_prime_power_total_comparison_two_of_invariant_binary hG hc Y σ ⊥ h0 hi hU' hm
  let W := Multiplicative F
  have hidx' : B'.index = p ^ 2 * Y.index := by
    have htop : splitKernelIntersection σ (⊤ : Subgroup E') = ⊤ := by
      ext x
      simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
    rw [← Subgroup.relIndex_top_right, splitSubgroup_relIndex σ B' ⊤ le_top,
      splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
      Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
      Subgroup.relIndex_top_right, htop, finrank_top, hU, finrank_bot, Nat.sub_zero]
  have hidx : B.index = p ^ 3 * Y.index := by
    have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
      ext x
      simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
    have hd : Module.finrank F (V ⧸ L) = 3 := by
      rw [e.finrank_eq, Module.finrank_prod, hU, Module.finrank_self]
    have hdim := L.finrank_quotient_add_finrank
    change Module.finrank F (V ⧸ L) + Module.finrank F L = Module.finrank F V at hdim
    rw [hd] at hdim
    rw [← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
      splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
      Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
      Subgroup.relIndex_top_right, htop, finrank_top,
      show Module.finrank F V - Module.finrank F L = 3 by omega]
  have hD' : Nat.card D = p ^ 2 * Y.index := hD.trans hidx'
  let : Finite D := Nat.finite_of_card_ne_zero (by rw [hD', hi]; exact mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (pow_ne_zero _ (by decide)))
  have hw : Nat.card W = p := by
    change Nat.card F = p
    rw [Nat.card_eq_fintype_card, ZMod.card]
  let k (b : Bool) : Subgroup W := if b then ⊤ else ⊥
  let j (z : Subgroup D × Bool) : Subgroup (D × W) := z.1.prod (k z.2)
  have hj : Function.Injective j := by
    intro x z hh
    have h₁ : x.1 = z.1 := by
      ext d
      have h := SetLike.ext_iff.mp hh (d, 1)
      simpa only [j, Subgroup.mem_prod, Subgroup.one_mem, and_true] using h
    have h₂ : k x.2 = k z.2 := by
      ext w
      have h := SetLike.ext_iff.mp hh (1, w)
      simpa only [j, Subgroup.mem_prod, Subgroup.one_mem, true_and] using h
    refine Prod.ext h₁ ?_
    have hne : (⊥ : Subgroup W) ≠ ⊤ := bot_ne_top
    cases hx : x.2 <;> cases hz : z.2
    · rfl
    · exact (hne (by simpa only [k, hx, hz, Bool.false_eq_true, if_false, if_true] using h₂)).elim
    · exact (hne (by simpa only [k, hx, hz, Bool.false_eq_true, if_false, if_true] using h₂.symm)).elim
    · rfl

  refine ⟨D × W, inferInstance, ?_, ?_⟩
  · rw [Nat.card_prod, hD', hw, hidx]
    ring
  · have hprod := Nat.card_le_card_of_injective j hj
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.mul_comm] at hprod
    exact (split_interval_card_le_twice_plane_of_bottom_line_scalar hG hc Y ρ L hL hi e σ χ he y hy hχ).trans
      ((Nat.mul_le_mul_left 2 hcount).trans hprod)

private theorem split_prime_power_total_comparison_three_of_prime_field_plane_bottom_line
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ a)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (hm : orderOf (p : ZMod 2) = 1)
    (σ : G →* (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (y : Y) (hy : σ y.val = 1) (hχ : χ y.val ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  have hU : Module.finrank (ZMod p) (ZMod p × ZMod p) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  let F := ZMod p
  let U := ULift.{u} (F × F)
  let d : (F × F) ≃ₗ[F] U := ULift.moduleEquiv.symm
  let σ' : G →* U ≃ₗ[F] U :=
    { toFun := fun g => (d.symm.trans (σ g)).trans d
      map_one' := by
        apply LinearEquiv.ext
        intro v
        change d (σ 1 (d.symm v)) = v
        rw [map_one]
        exact d.apply_symm_apply v
      map_mul' := by
        intro g h
        apply LinearEquiv.ext
        intro v
        change d (σ (g * h) (d.symm v)) = d (σ g (d.symm (d (σ h (d.symm v)))))
        rw [map_mul, d.symm_apply_apply]
        rfl }
  let e' := e.trans (d.prodCongr (LinearEquiv.refl F F))
  have he' (g v) : e' (quotientModuleAction ρ L hL g v) = (σ' g (e' v).1, (χ g : F) * (e' v).2) := by
    change (d (e (quotientModuleAction ρ L hL g v)).1, (e (quotientModuleAction ρ L hL g v)).2) =
      (d (σ g (d.symm (d (e v).1))), (χ g : F) * (e v).2)
    rw [he, d.symm_apply_apply]
  have hy' : σ' y.val = 1 := by
    apply LinearEquiv.ext
    intro v
    change d (σ y.val (d.symm v)) = v
    rw [hy]
    exact d.apply_symm_apply v
  exact split_prime_power_total_comparison_three_of_binary_bottom_line_scalar
    hG hc Y ρ L hL hi e' (d.finrank_eq.symm.trans hU) hm σ' χ he' y hy' hχ

/-- For a binary action with an irreducible commuting plane and a
complementary scalar line, all bottom actions admit an exact-index comparison. -/
theorem split_prime_power_total_comparison_three_of_binary_commuting_irreducible_plane
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ a)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (hm : orderOf (p : ZMod 2) = 1)
    (σ : G →* (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (hcomm : ∀ g h, σ g * σ h = σ h * σ g)
    (hirr : ∀ D : Submodule (ZMod p) (ZMod p × ZMod p),
      (∀ g v, v ∈ D → σ g v ∈ D) → D = ⊥ ∨ D = ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic σ.range := isCyclic_range_of_commuting_irreducible_action σ hcomm hirr
  by_cases hσY : σ.comp Y.subtype = 1
  · by_cases hχY : χ.comp Y.subtype = 1
    · exact split_prime_power_total_comparison_three_of_cyclic_plane_trivial_bottom
        hG hc Y ρ L hL hi hm e σ χ he hσY hχY
    · obtain ⟨y, hy⟩ : ∃ y : Y, χ y.val ≠ 1 := by
        by_contra hn
        push Not at hn
        exact hχY (MonoidHom.ext hn)
      exact split_prime_power_total_comparison_three_of_prime_field_plane_bottom_line
        hG hc Y ρ L hL hi e hm σ χ he y (DFunLike.congr_fun hσY y) hy
  · exact split_prime_power_total_comparison_three_of_binary_commuting_plane_active_bottom_plane
      hG hc Y ρ L hL hi e σ χ he hcomm hirr hσY

/-- Linear automorphisms of the coefficient field act by a unit-valued character. -/
theorem exists_scalar_character_of_field_action {G F : Type*} [Group G] [Field F]
    (τ : G →* F ≃ₗ[F] F) :
    ∃ χ : G →* Fˣ, ∀ g x, τ g x = (χ g : F) * x := by
  have he (g : G) (x : F) : τ g x = τ g 1 * x := by
    calc
      τ g x = τ g (x • (1 : F)) := by rw [smul_eq_mul, mul_one]
      _ = τ g 1 * x := by rw [map_smul, smul_eq_mul, mul_comm]
  let χ : G →* Fˣ :=
    { toFun := fun g => Units.mk0 (τ g 1) (fun h => one_ne_zero ((τ g).injective (h.trans (map_zero _).symm)))
      map_one' := Units.ext (congrArg (fun e : F ≃ₗ[F] F => e 1) τ.map_one)
      map_mul' := fun g h => Units.ext (by
        change τ (g * h) 1 = τ g 1 * τ h 1
        rw [map_mul, LinearEquiv.mul_apply, he g]) }
  exact ⟨χ, he⟩

/-- Combine two scalar coordinates on a reducible plane with those of
the complementary line. -/
theorem split_prime_power_total_comparison_three_of_reducible_plane
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hm : orderOf (p : ZMod q) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (σ : G →* (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p))
    (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (U : Submodule (ZMod p) (ZMod p × ZMod p)) (hU₀ : U ≠ ⊥) (hU₁ : U ≠ ⊤)
    (hU : ∀ g, ∀ v ∈ U, σ g v ∈ U) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  have hd : Module.finrank F (F × F) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  obtain ⟨d, χ₁, χ₂, he'⟩ :=
    exists_two_scalar_characters_of_reducible_plane hG hc σ hd U hU₀ hU₁ hU
  let t : ((F × F) × F) ≃ₗ[F] (Fin 3 → F) :=
    { toFun := fun v => ![v.1.1, v.1.2, v.2]
      invFun := fun f => ((f 0, f 1), f 2)
      left_inv := fun _ => rfl
      right_inv := by intro f; funext i; fin_cases i <;> rfl
      map_add' := by intro v w; funext i; fin_cases i <;> rfl
      map_smul' := by intro c v; funext i; fin_cases i <;> rfl }
  let f := (e.trans (d.prodCongr (LinearEquiv.refl F F))).trans t
  let ξ : Fin 3 → G →* Fˣ := ![χ₁, χ₂, χ]
  have hf (g v i) : f (quotientModuleAction ρ L hL g v) i = (ξ i g : F) * f v i := by
    have hh := he g v
    have hh' := he' g (e v).1
    fin_cases i
    · change (d (e (quotientModuleAction ρ L hL g v)).1).1 = (χ₁ g : F) * (d (e v).1).1
      rw [hh]
      exact congrArg Prod.fst hh'
    · change (d (e (quotientModuleAction ρ L hL g v)).1).2 = (χ₂ g : F) * (d (e v).1).2
      rw [hh]
      exact congrArg Prod.snd hh'
    · change (e (quotientModuleAction ρ L hL g v)).2 = (χ g : F) * (e v).2
      exact congrArg Prod.snd hh
  have hQ : Module.finrank F (V ⧸ L) = 3 := by
    rw [e.finrank_eq, Module.finrank_prod, hd, Module.finrank_self]
  exact split_prime_power_total_comparison_three_of_invariant_diagonal hG hc Y ρ L hL hi hQ hm f ξ hf

/-- The coprime binary three-space comparison reduces to a plane with noncommuting image.
The other branches follow from the plane-and-line normal form. -/
theorem split_prime_power_total_comparison_three_binary_or_noncommuting_plane
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod 2) = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let F := ZMod p
    (∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D)) ∨
    (∃ (e : (V ⧸ L) ≃ₗ[F] ((F × F) × F)) (σ : G →* (F × F) ≃ₗ[F] (F × F)) (χ : G →* Fˣ),
      (∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : F) * (e v).2)) ∧
      (∀ U : Submodule F (F × F), (∀ g v, v ∈ U → σ g v ∈ U) → U = ⊥ ∨ U = ⊤) ∧
      ¬ IsMulCommutative σ.range ∧
      (σ.comp Y.subtype = 1 → χ.comp Y.subtype = 1 ∧
        4 ≤ ((extensionFieldUnitAction F F (F × F)).range.comap σ).index ∧ 3 ≤ a)) := by
  classical
  let F := ZMod p
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hp : Odd p := by
    have h : ¬ 2 ∣ p := Nat.prime_two.coprime_iff_not_dvd.mp hc.symm
    rw [Nat.odd_iff]
    omega
  obtain ⟨e, σ, τ, he⟩ :=
    exists_plane_line_decomposition_of_three_dimensional_binary_action hG hp hd (quotientModuleAction ρ L hL)
  obtain ⟨χ, hχ⟩ := exists_scalar_character_of_field_action τ
  have he' (g v) : e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : F) * (e v).2) := by
    rw [he, hχ]
  by_cases hirr : ∀ U : Submodule F (F × F), (∀ g v, v ∈ U → σ g v ∈ U) → U = ⊥ ∨ U = ⊤
  · by_cases hcomm : IsMulCommutative σ.range
    · left
      exact split_prime_power_total_comparison_three_of_binary_commuting_irreducible_plane
        hG hc Y ρ L hL hi e hm σ χ he'
        (fun g h => congrArg Subtype.val (hcomm.is_comm.comm (σ.rangeRestrict g) (σ.rangeRestrict h))) hirr
    · by_cases h : σ.comp Y.subtype = 1 ∧ χ.comp Y.subtype ≠ 1
      · obtain ⟨y, hy⟩ : ∃ y : Y, χ y.val ≠ 1 := by
          by_contra hn
          push Not at hn
          exact h.2 (MonoidHom.ext hn)
        exact Or.inl (split_prime_power_total_comparison_three_of_prime_field_plane_bottom_line
          hG hc Y ρ L hL hi e hm σ χ he' y (DFunLike.congr_fun h.1 y) hy)
      right
      refine ⟨e, σ, χ, he', hirr, hcomm, fun hY => ⟨?_, ?_⟩⟩
      · by_contra hn
        exact h ⟨hY, hn⟩
      · have hYker : Y ≤ σ.ker := fun g hg =>
          MonoidHom.mem_ker.mpr (DFunLike.congr_fun hY (⟨g, hg⟩ : Y))
        exact binary_action_indices_of_noncommuting_range hG σ Y hYker hi hcomm
  · push Not at hirr
    obtain ⟨U, hU, hU₀, hU₁⟩ := hirr
    exact Or.inl (split_prime_power_total_comparison_three_of_reducible_plane
      hG hc Y ρ L hL hi hm e σ χ he' U hU₀ hU₁ hU)

/-- If one eigenvalue on a three-space differs from the other two,
an invariant subspace splits across that eigenline and the other coordinates. -/
theorem submodule_eq_prod_of_separated_diagonal_line {F : Type*} [Field F]
    (D : Submodule F ((F × F) × F)) {c d t : F}
    (htc : t ≠ c) (htd : t ≠ d)
    (hD : ∀ v ∈ D, ((c * v.1.1, d * v.1.2), t * v.2) ∈ D) :
    D = (D.comap (LinearMap.inl F (F × F) F)).prod
      (D.comap (LinearMap.inr F (F × F) F)) := by
  apply le_antisymm
  · intro v hv
    let x : (F × F) × F := ((0, (d - c) * v.1.2), (t - c) * v.2)
    have hx : x ∈ D := by
      have hh := D.sub_mem (hD v hv) (D.smul_mem c hv)
      change ((c * v.1.1 - c * v.1.1, d * v.1.2 - c * v.1.2), t * v.2 - c * v.2) ∈ D at hh
      rwa [sub_self, ← sub_mul, ← sub_mul] at hh
    have hh := D.sub_mem (hD x hx) (D.smul_mem d hx)
    change ((c * x.1.1 - d * x.1.1, d * x.1.2 - d * x.1.2), t * x.2 - d * x.2) ∈ D at hh
    rw [sub_self, ← sub_mul, ← sub_mul] at hh
    have hy : (((0 : F), (0 : F)), ((t - d) * (t - c)) * v.2) ∈ D := by
      simpa only [x, mul_zero, sub_zero, mul_assoc] using hh
    have hz := D.smul_mem ((t - d) * (t - c))⁻¹ hy
    change ((((t - d) * (t - c))⁻¹ * 0, ((t - d) * (t - c))⁻¹ * 0),
      ((t - d) * (t - c))⁻¹ * (((t - d) * (t - c)) * v.2)) ∈ D at hz
    rw [mul_zero, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (sub_ne_zero.mpr htd)
      (sub_ne_zero.mpr htc)), one_mul] at hz
    refine ⟨?_, hz⟩
    change (v.1, 0) ∈ D
    simpa [Prod.sub_def] using D.sub_mem hv hz
  · intro v hv
    have h := D.add_mem (show (v.1, 0) ∈ D from hv.1) (show (0, v.2) ∈ D from hv.2)
    simpa [Prod.add_def] using h

/-- The weighted sum of codimensions in a plane over the prime field. -/
theorem sum_pow_codim_submodules_plane_le {V : Type*} [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] [Fintype (Submodule (ZMod p) V)]
    (hd : Module.finrank (ZMod p) V = 2) :
    (∑ D : Submodule (ZMod p) V, p ^ (2 - Module.finrank (ZMod p) D)) ≤
      p ^ 2 + 1 + (p + 1) * p := by
  classical
  let F := ZMod p
  let S := (Finset.univ.erase (⊥ : Submodule F V)).erase ⊤
  let w (D : Submodule F V) := p ^ (2 - Module.finrank F D)
  have hne : (⊤ : Submodule F V) ≠ ⊥ := by
    intro h
    have hh : Module.finrank F (⊤ : Submodule F V) = Module.finrank F (⊥ : Submodule F V) :=
      congrArg (fun D : Submodule F V => Module.finrank F D) h
    rw [finrank_top, hd, finrank_bot] at hh
    contradiction
  have ht : (⊤ : Submodule F V) ∈ Finset.univ.erase (⊥ : Submodule F V) :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have hsize := card_submodule_le_prime_add_three_of_finrank_le_two hd.le
  rw [Nat.card_eq_fintype_card] at hsize
  change Fintype.card (Submodule F V) ≤ p + 3 at hsize
  have hS : S.card ≤ p + 1 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem ht, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hmiddle (D : Submodule F V) (hD : D ∈ S) : w D = p := by
    have h₁ := Finset.ne_of_mem_erase hD
    have h₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hD)
    have hl := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h₁)
    rw [finrank_top, hd] at hl
    have hn : Module.finrank F D ≠ 0 := fun h => h₀ (Submodule.finrank_eq_zero.mp h)
    have he : Module.finrank F D = 1 := by omega
    dsimp [w]
    rw [he]
    simp
  change (∑ D, w D) ≤ _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⊥ : Submodule F V)),
    ← Finset.sum_erase_add _ _ ht]
  rw [show (∑ D ∈ S, w D) = ∑ _ ∈ S, p from Finset.sum_congr rfl hmiddle]
  have hd' : Module.finrank F V = 2 := hd
  simp only [w, finrank_top, hd', Nat.sub_self, finrank_bot, Nat.sub_zero, pow_zero,
    Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ (p + 1) * p + 1 + p ^ 2 := Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right p hS) 1) _
    _ = _ := by ac_rfl

/-- A separated eigenline gives independent plane and line codimension weights. -/
theorem split_projection_fiber_le_of_separated_diagonal_line {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a) (J : Subgroup G)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (j : J) {c d t : ZMod p} (htc : t ≠ c) (htd : t ≠ d)
    (he : ∀ v, e (quotientModuleAction ρ L hL j.val v) =
      ((c * (e v).1.1, d * (e v).1.2), t * (e v).2)) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      (p + 1) * (p ^ 2 + 1 + (p + 1) * p) := by
  classical
  let F := ZMod p
  let U := F × F
  let A := U × F
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Fintype T := Fintype.ofFinite _
  let : Fintype (Submodule F U) := Fintype.ofFinite _
  let f := e.toLinearMap.comp L.mkQ
  have hf : Function.Surjective f := e.surjective.comp L.mkQ_surjective
  have hker : f.ker = L := by
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  let W (z : T) := z.val.val.2.map f
  let S (z : T) := (W z).comap (LinearMap.inl F U F)
  let B (z : T) := (W z).comap (LinearMap.inr F U F)
  have hW (z : T) : W z = (S z).prod (B z) := by
    apply submodule_eq_prod_of_separated_diagonal_line _ htc htd
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    change ((c * (e (L.mkQ x)).1.1, d * (e (L.mkQ x)).1.2), t * (e (L.mkQ x)).2) ∈ W z
    rw [← he, quotientModuleAction_mkQ]
    exact Submodule.mem_map.mpr ⟨_, z.val.property.2.2 j.val (z.property.symm ▸ j.property) x hx, rfl⟩
  have hB (z : T) : B z = ⊥ ∨ B z = ⊤ := by
    by_cases h : B z = ⊥
    · exact Or.inl h
    · right
      obtain ⟨b, hb, hb₀⟩ := (B z).ne_bot_iff.mp h
      apply top_unique
      intro x _
      simpa only [smul_eq_mul, div_mul_cancel₀ _ hb₀] using (B z).smul_mem (x / b) hb
  let b (z : T) : Submodule F U × Bool := (S z, decide (B z = ⊤))
  have hcomap (z : T) : (W z).comap f = z.val.val.2 := by
    rw [Submodule.comap_map_eq, hker, sup_eq_left.mpr z.val.property.2.1]
  have hb : Function.Injective b := by
    intro x z hh
    have hS : S x = S z := congrArg Prod.fst hh
    have hB' : B x = B z := by
      have htop : B x = ⊤ ↔ B z = ⊤ := decide_eq_decide.mp (congrArg Prod.snd hh)
      by_cases hx : B x = ⊤
      · exact hx.trans (htop.mp hx).symm
      · exact ((hB x).resolve_right hx).trans ((hB z).resolve_right (hx ∘ htop.mpr)).symm
    have hW' : W x = W z := by rw [hW x, hW z, hS, hB']
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext (x.property.trans z.property.symm)
    rw [← hcomap x, ← hcomap z, hW']
  have hU : Module.finrank F U = 2 := by simp [U, Module.finrank_prod]
  have hA : Module.finrank F A = 3 := by rw [Module.finrank_prod, hU, Module.finrank_self]
  have hdim (z : T) : Module.finrank F (V ⧸ z.val.val.2) =
      (2 - Module.finrank F (S z)) + (1 - Module.finrank F (B z)) := by
    let m := (W z).mkQ.comp f
    have hm : m.ker = z.val.val.2 := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, hcomap]
    have hq : Module.finrank F (V ⧸ z.val.val.2) = Module.finrank F (A ⧸ W z) :=
      ((Submodule.quotEquivOfEq _ _ hm.symm).trans
        (m.quotKerEquivOfSurjective ((W z).mkQ_surjective.comp hf))).finrank_eq
    let P := (S z).prod (B z)
    let d : P ≃ₗ[F] (S z × B z) :=
      { toFun := fun v => (⟨v.val.1, v.property.1⟩, ⟨v.val.2, v.property.2⟩)
        invFun := fun x => ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hd := d.finrank_eq
    rw [Module.finrank_prod] at hd
    have hfW := (W z).finrank_quotient_add_finrank
    rw [hA, ← hq] at hfW
    have hWdim : Module.finrank F (W z) = Module.finrank F P :=
      congrArg (fun D : Submodule F A => Module.finrank F D) (hW z)
    rw [hWdim, hd] at hfW
    have hs := Submodule.finrank_le (S z)
    have ht := Submodule.finrank_le (B z)
    rw [hU] at hs
    rw [Module.finrank_self] at ht
    omega
  let w (u : Submodule F U × Bool) :=
    p ^ (2 - Module.finrank F u.1) * (if u.2 then 1 else p)
  have hw (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ w (b z) := by
    refine (splitCoordinateMultiplicity_le_prime_pow_intersection_codimension Y ρ L z.val).trans_eq ?_
    rw [hdim, pow_add]
    change p ^ (2 - Module.finrank F (S z)) * p ^ (1 - Module.finrank F (B z)) =
      p ^ (2 - Module.finrank F (S z)) * (if (b z).2 then 1 else p)
    rcases hB z with h | h
    · have hne : B z ≠ ⊤ := fun he => bot_ne_top (h.symm.trans he)
      have hd : Module.finrank F (B z) = 0 := Submodule.finrank_eq_zero.mpr h
      have hb₀ : (b z).2 = false := decide_eq_false hne
      rw [hd, hb₀, Nat.sub_zero, pow_one]
      rfl
    · have hd : Module.finrank F (B z) = 1 := by rw [h, finrank_top, Module.finrank_self]
      have hb₁ : (b z).2 = true := decide_eq_true h
      rw [hd, hb₁, Nat.sub_self, pow_zero]
      rfl
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
  change (∑ z : T, splitCoordinateMultiplicity Y ρ L z.val) ≤ _
  calc
    _ ≤ ∑ z : T, w (b z) := Finset.sum_le_sum (fun z _ => hw z)
    _ = ∑ z ∈ Finset.univ.image b, w z := by rw [Finset.sum_image hb.injOn]
    _ ≤ ∑ z : Submodule F U × Bool, w z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = (p + 1) * ∑ D : Submodule F U, p ^ (2 - Module.finrank F D) := by
      rw [← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D _
      simp [w]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_pow_codim_submodules_plane_le hU)

/-- For a nonscalar projection of the plane block, either irreducibility
limits the fiber to four coordinates, or a separated eigenline gives the
plane-and-line codimension capacity. -/
theorem split_projection_fiber_le_of_nonscalar_plane_block {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a) (J : Subgroup G)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (σ : G →* (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (hJ : ¬ J ≤ (extensionFieldUnitAction (ZMod p) (ZMod p) (ZMod p × ZMod p)).range.comap σ) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      (p + 1) * (p ^ 2 + 1 + (p + 1) * p) := by
  classical
  let F := ZMod p
  let U := F × F
  let A := U × F
  let σ' := σ.comp J.subtype
  let χ' := χ.comp J.subtype
  have hd : Module.finrank F U = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  by_cases hirr : ∀ D : Submodule F U, (∀ g v, v ∈ D → σ' g v ∈ D) → D = ⊥ ∨ D = ⊤
  · have hQ : Module.finrank F (V ⧸ L) = 3 := by
      rw [e.finrank_eq, Module.finrank_prod, hd, Module.finrank_self]
    let τ : J →* F ≃ₗ[F] F := (extensionFieldUnitAction F F F).comp χ'
    have hb := split_projection_fiber_bound_of_irreducible_plane_line (r := 3) hc Y ρ L hL hi J e σ' τ
      (fun j v => he j.val v) hirr (fun z _ => by
        have h := splitCoordinateMultiplicity_le_prime_pow_relative_dimension Y ρ L z
        change splitCoordinateMultiplicity Y ρ L z ≤ p ^ Module.finrank F (V ⧸ L) at h
        rwa [hQ] at h)
    refine hb.trans ?_
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change p ^ min 3 0 + (p ^ min 3 1 + (p ^ min 3 2 + (p ^ min 3 3 + 0))) ≤ _
    norm_num
    calc
      _ ≤ 2 * p ^ 3 + 3 * p ^ 2 + 2 * p + 1 := by omega
      _ = _ := by ring
  push Not at hirr
  obtain ⟨D, hD, hD₀, hD₁⟩ := hirr
  obtain ⟨t, χ₁, χ₂, ht⟩ :=
    exists_two_scalar_characters_of_reducible_plane (hG.to_subgroup J) hc σ' hd D hD₀ hD₁ hD
  have hχ : χ₁ ≠ χ₂ := by
    intro h
    apply hJ
    intro g hg
    refine ⟨χ₂ ⟨g, hg⟩, ?_⟩
    apply LinearEquiv.ext
    intro v
    apply t.injective
    change t ((χ₂ ⟨g, hg⟩ : F) • v) = t (σ' ⟨g, hg⟩ v)
    rw [ht, h, map_smul]
    rfl
  obtain ⟨j, hj⟩ : ∃ j : J, (χ₁ j : F) ≠ (χ₂ j : F) := by
    by_contra hn
    push Not at hn
    exact hχ (MonoidHom.ext fun j => Units.ext (hn j))
  let e₀ := e.trans (t.prodCongr (LinearEquiv.refl F F))
  have he₀ (v) : e₀ (quotientModuleAction ρ L hL j.val v) =
      (((χ₁ j : F) * (e₀ v).1.1, (χ₂ j : F) * (e₀ v).1.2), (χ j.val : F) * (e₀ v).2) := by
    change (t (e (quotientModuleAction ρ L hL j.val v)).1, (e (quotientModuleAction ρ L hL j.val v)).2) = _
    rw [he]
    change (t (σ' j (e v).1), (χ j.val : F) * (e v).2) = _
    rw [ht]
    rfl
  by_cases h : (χ₁ j : F) = (χ j.val : F)
  · let r : A ≃ₗ[F] A :=
      { toFun := fun v => ((v.1.1, v.2), v.1.2)
        invFun := fun v => ((v.1.1, v.2), v.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    apply split_projection_fiber_le_of_separated_diagonal_line hc Y ρ L hL hi J
      (e₀.trans r) j hj.symm (h ▸ hj.symm)
    intro v
    exact congrArg r (he₀ v)
  · let r : A ≃ₗ[F] A :=
      { toFun := fun v => ((v.1.2, v.2), v.1.1)
        invFun := fun v => ((v.2, v.1.1), v.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    apply split_projection_fiber_le_of_separated_diagonal_line hc Y ρ L hL hi J
      (e₀.trans r) j hj h
    intro v
    exact congrArg r (he₀ v)

/-- The diagonal three-space active weight has at least twice the
plane-and-line codimension capacity in odd characteristic. -/
theorem twice_plane_line_codimension_capacity_le_scalar_three {p : ℕ} (hp : 3 ≤ p) :
    2 * ((p + 1) * (p ^ 2 + 1 + (p + 1) * p)) ≤
      p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  have he :
      (k + 3) ^ 3 + 1 + ((k + 3) ^ 2 + (k + 3) + 1) * ((k + 3) ^ 2 + (k + 3)) =
      2 * (((k + 3) + 1) * ((k + 3) ^ 2 + 1 + ((k + 3) + 1) * (k + 3))) +
        (k ^ 4 + 11 * k ^ 3 + 41 * k ^ 2 + 54 * k + 8) := by ring
  omega

/-- A common fiber bound and a rarer heavy bound fit a single scalar mark
when the active model weight is at least twice the common bound. -/
theorem three_space_weight_comparison_of_count_gap {N R C b u m : ℕ}
    (hNR : 2 * N ≤ R) (hCR : C ≤ R) (hbu : b ≤ u) (hum : 3 * u ≤ m) :
    N * m + (R - N) * b ≤ C * m + (R - C) * (m - u) := by
  have hN : N ≤ R := by omega
  have hu : u ≤ m := by omega
  have hb : b ≤ m := hbu.trans hu
  have hweight : (R - C) * u ≤ (R - N) * (m - b) := calc
    _ ≤ R * u := Nat.mul_le_mul_right u (Nat.sub_le _ _)
    _ ≤ (2 * (R - N)) * u := Nat.mul_le_mul_right u (by omega)
    _ = (R - N) * (2 * u) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have he₁ : N * m + (R - N) * b + (R - N) * (m - b) = R * m := by
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hb, ← Nat.add_mul, Nat.add_sub_of_le hN]
  have he₂ : C * m + (R - C) * (m - u) + (R - C) * u = R * m := by
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hu, ← Nat.add_mul, Nat.add_sub_of_le hCR]
  omega

/-- In a binary three-space with a noncommuting plane image and trivial
bottom action, the scalar preimage confines the heavier source weights. -/
theorem split_prime_power_total_comparison_three_of_scalar_plane_preimage_index_ge_four
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p b : ℕ} [Fact p.Prime] (hp : 3 ≤ p) [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ (b + 2))
    (hb : 1 ≤ b) (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod 2) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (σ : G →* (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) (ξ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (ξ g : ZMod p) * (e v).2))
    (hYS : Y ≤ (extensionFieldUnitAction (ZMod p) (ZMod p) (ZMod p × ZMod p)).range.comap σ)
    (hS : 4 ≤ ((extensionFieldUnitAction (ZMod p) (ZMod p) (ZMod p × ZMod p)).range.comap σ).index) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := ZMod p
  let F₂ := ZMod 2
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let Z := {U : Subgroup E // B ≤ U}
  let S := (extensionFieldUnitAction F F (F × F)).range.comap σ
  let I := {J : Subgroup G // Y ≤ J}
  let I₀ := {J : I // J.val ≤ S}
  let C := Nat.card (Submodule F Q)
  let R := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
  let N := (p + 1) * (p ^ 2 + 1 + (p + 1) * p)
  let W := Fin b → F₂
  let W₁ := W × F₂
  let W₂ := W₁ × F₂
  let T := Multiplicative W₂
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  have hnR : 2 * N ≤ R := twice_plane_line_codimension_capacity_le_scalar_three hp
  have hfull (J : Subgroup G) :
      Nat.card {U : Z // U.val.map SemidirectProduct.rightHom = J} ≤ max C R := by
    let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    have hh := split_projection_fiber_bounds_by_fixed_rank_in_three
      hG hc Y ρ L (fun g _ => hL g) hi hd hm J
    have hh := hh.1
    rwa [if_pos (show J ≤ linearSubspaceStabilizer ρ L from fun g _ => ⟨hL g, hL g⁻¹⟩)] at hh
  by_cases hCR : C < R
  swap
  · have hh (J : Subgroup G) := (hfull J).trans_eq (max_eq_left (le_of_not_gt hCR))
    exact ⟨Multiplicative Q × Multiplicative (Fin (b + 2) → F₂), inferInstance,
      split_prime_power_total_comparison_of_projection_bounds Y ρ L (fun g _ => hL g) hi hh⟩
  have hsource : Nat.card Z ≤ N * Nat.card I + (R - N) * Nat.card I₀ := by
    apply split_interval_card_le_of_marked_projection_bounds Y ρ L (fun g _ => hL g) (fun J => J ≤ S)
    intro J
    dsimp only
    by_cases hJ : J ≤ S
    · exact (hfull J).trans_eq (by rw [max_eq_right hCR.le, if_pos hJ]; omega)
    · rw [if_neg hJ, add_zero]
      exact split_projection_fiber_le_of_nonscalar_plane_block hG hc Y ρ L hL hi J e σ ξ he hJ
  have hSub (X : Type) [AddCommGroup X] [Module F₂ X] :
      Nat.card (Subgroup (Multiplicative X)) = Nat.card (Submodule F₂ X) :=
    Nat.card_congr (AddSubgroup.toSubgroup.toEquiv.symm.trans (AddSubgroup.toZModSubmodule 2).toEquiv)
  have hW : Module.finrank F₂ W = b := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hW₂ : Module.finrank F₂ W₂ = b + 2 := by
    change Module.finrank F₂ ((W × F₂) × F₂) = _
    rw [Module.finrank_prod, Module.finrank_prod, hW, Module.finrank_self]
  have hI : Nat.card I ≤ Nat.card (Submodule F₂ W₂) := by
    obtain ⟨e, _⟩ := prime_power_interval_rank_embedding Y hi
    let f : (Fin (b + 2) → F₂) ≃ₗ[F₂] W₂ := LinearEquiv.ofFinrankEq _ _
      (by rw [hW₂, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    exact (Finite.card_le_of_embedding e).trans_eq
      ((Nat.card_congr f.toAddEquiv.toMultiplicative.mapSubgroup.toEquiv).trans (hSub W₂))
  obtain ⟨c, _, hcS⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
    (hi ▸ Subgroup.relIndex_dvd_index_of_le hYS)
  have hcb : c ≤ b := by
    have h := Subgroup.relIndex_mul_index hYS
    rw [hcS, hi] at h
    have hh := (Nat.mul_le_mul_left (2 ^ c) hS).trans_eq h
    change 2 ^ c * 2 ^ 2 ≤ 2 ^ (b + 2) at hh
    rw [← pow_add] at hh
    exact Nat.le_of_add_le_add_right ((pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hh)
  have hI₀ : Nat.card I₀ ≤ Nat.card (Submodule F₂ W) :=
    (card_projection_interval_inside_le_elementary Y S hcS hcb).trans_eq (hSub W)
  have hWU : Module.finrank F₂ W₁ = b + 1 := by rw [Module.finrank_prod, hW, Module.finrank_self]
  have hM : 3 * Nat.card (Submodule F₂ W₁) ≤ Nat.card (Submodule F₂ W₂) := by
    have hh := triple_card_submodule_add_one_le_prod_binary (V := W₁) (by rw [hWU]; omega)
    exact (Nat.le_succ _).trans hh
  have hB : Nat.card (Submodule F₂ W) ≤ Nat.card (Submodule F₂ W₁) := by
    let i (D : Submodule F₂ W) := D.map (LinearMap.inl F₂ W F₂)
    refine Nat.card_le_card_of_injective i (fun X Z h => ?_)
    exact Submodule.map_injective_of_injective LinearMap.inl_injective h
  have hbound := (hsource.trans (Nat.add_le_add (Nat.mul_le_mul_left N hI) (Nat.mul_le_mul_left _ hI₀))).trans
    (three_space_weight_comparison_of_count_gap hnR hCR.le hB hM)
  -- The marked model uses the final coordinate of the elementary binary projection.
  have hdiv : 2 ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := 2) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  let pr : T →* Multiplicative F₂ :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let χ := ψ.comp pr
  let α := (extensionFieldUnitAction F F Q).comp χ
  let D := Multiplicative Q ⋊[linearActionMulAut α] T
  have hT : Nat.card T = 2 ^ (b + 2) := by
    change Nat.card W₂ = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F₂), hW₂, ZMod.card]
  have hinactive := (card_inactive_binary_projections_le (A := W₁) ψ hψ).trans_eq (hSub W₁)
  have hsum : Nat.card {J : Subgroup T // χ.comp J.subtype = 1} +
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} = Nat.card (Subgroup T) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun J : Subgroup T => χ.comp J.subtype = 1))
  have hmark : Nat.card (Submodule F₂ W₂) - Nat.card (Submodule F₂ W₁) ≤
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} := by
    rw [hSub W₂] at hsum
    change Nat.card {J : Subgroup T // χ.comp J.subtype = 1} ≤ Nat.card (Submodule F₂ W₁) at hinactive
    omega
  have hmodel := scalar_three_space_model_card_ge_of_active_projection_count hc hT hd χ hCR.le
  dsimp only at hmodel
  have hh := hbound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (R - C) hmark) _)
  rw [← hSub W₂] at hh
  refine ⟨D, inferInstance, ?_, hh.trans hmodel⟩
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hT,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, hi, htop, finrank_top]
  exact congrArg (· * 2 ^ (b + 2)) hQ

/-- For a noncommuting binary plane with trivial bottom plane action,
the exact-index comparison holds with any action on the complementary line. -/
theorem split_prime_power_total_comparison_three_of_binary_noncommuting_plane_trivial_bottom_plane
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ a)
    (hm : orderOf (p : ZMod 2) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (σ : G →* (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (hcomm : ¬ IsMulCommutative σ.range) (hY : σ.comp Y.subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  have hd : Module.finrank F (V ⧸ L) = 3 := by
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  have hp : 3 ≤ p := by
    have hp₂ := (Fact.out : p.Prime).two_le
    by_contra! h
    have he : p = 2 := by omega
    subst p
    norm_num at hc
  have hYker : Y ≤ σ.ker := fun g hg =>
    MonoidHom.mem_ker.mpr (DFunLike.congr_fun hY (⟨g, hg⟩ : Y))
  obtain ⟨hs, ha⟩ := binary_action_indices_of_noncommuting_range hG σ Y hYker hi hcomm
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  exact split_prime_power_total_comparison_three_of_scalar_plane_preimage_index_ge_four hp hG hc Y ρ L hL
    hi (by omega) hd hm e σ χ he (hYker.trans (MonoidHom.ker_le_comap σ _)) hs

/-- For invariant bottom in binary relative dimension three, only an
active bottom on a noncommuting irreducible plane remains. -/
theorem split_prime_power_total_comparison_three_binary_or_active_noncommuting_plane
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod 2) = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let F := ZMod p
    (∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D)) ∨
    (∃ (e : (V ⧸ L) ≃ₗ[F] ((F × F) × F)) (σ : G →* (F × F) ≃ₗ[F] (F × F)) (χ : G →* Fˣ),
      (∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : F) * (e v).2)) ∧
      (∀ U : Submodule F (F × F), (∀ g v, v ∈ U → σ g v ∈ U) → U = ⊥ ∨ U = ⊤) ∧
      ¬ IsMulCommutative σ.range ∧ σ.comp Y.subtype ≠ 1) := by
  rcases split_prime_power_total_comparison_three_binary_or_noncommuting_plane hG hc Y ρ L hL hi hd hm with
    h | ⟨e, σ, χ, he, hirr, hcomm, _⟩
  · exact Or.inl h
  · by_cases h : σ.comp Y.subtype = 1
    · exact Or.inl (split_prime_power_total_comparison_three_of_binary_noncommuting_plane_trivial_bottom_plane
        hG hc Y ρ L hL hi hm e σ χ he hcomm h)
    · exact Or.inr ⟨e, σ, χ, he, hirr, hcomm, h⟩

/-- A nonzero proper bottom-fixed plane subspace confines the heavy
projection weights to its proper stabilizer. -/
theorem split_prime_power_total_comparison_three_of_active_plane_bottom_fixed_line
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hm : orderOf (p : ZMod q) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (σ : G →* (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (hirr : ∀ D : Submodule (ZMod p) (ZMod p × ZMod p),
      (∀ g v, v ∈ D → σ g v ∈ D) → D = ⊥ ∨ D = ⊤)
    (hY : σ.comp Y.subtype ≠ 1) (hA : linear_fixed_submodule Y σ ≠ ⊥) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let U := F × F
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y σ
  let S := linearSubspaceStabilizer σ A
  have hd : Module.finrank F U = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  have hQ : Module.finrank F (V ⧸ L) = 3 := by
    rw [e.finrank_eq, Module.finrank_prod, hd, Module.finrank_self]
  have hA' : A ≠ ⊤ := by
    intro ht
    apply hY
    apply MonoidHom.ext
    intro g
    apply LinearEquiv.ext
    intro v
    exact (show v ∈ A from ht.symm ▸ Submodule.mem_top) g.val g.property
  have hβ : β.comp Y.subtype ≠ 1 := by
    intro h
    apply hY
    apply MonoidHom.ext
    intro y
    apply LinearEquiv.ext
    intro v
    have hh := DFunLike.congr_fun (DFunLike.congr_fun h y) (e.symm (v, 0))
    change β y.val (e.symm (v, 0)) = e.symm (v, 0) at hh
    have hh' := he y.val (e.symm (v, 0))
    rw [hh, e.apply_symm_apply] at hh'
    exact (congrArg Prod.fst hh').symm
  have hS : S ≠ ⊤ := by
    intro h
    exact (hirr A (fun g => (show g ∈ S from h.symm ▸ Subgroup.mem_top g).1)).elim hA hA'
  have hYS : Y ≤ S := by
    intro y hy
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · change σ y v ∈ A
      rwa [show σ y v = v from hv y hy]
    · change σ y⁻¹ v ∈ A
      rwa [show σ y⁻¹ v = v from hv y⁻¹ (Y.inv_mem hy)]
  have hred (J : Subgroup G) (hYJ : Y ≤ J) (U : Submodule F U) (hU₀ : U ≠ ⊥) (hU₁ : U ≠ ⊤)
      (hU : ∀ g ∈ J, ∀ v ∈ U, σ g v ∈ U) : J ≤ S := by
    let τ := σ.comp J.subtype
    have hfix := linear_fixed_submodule_invariant_of_reducible_plane (hG.to_subgroup J) hc
      τ (Y.subgroupOf J) hd U hU₀ hU₁ (fun g => hU g.val g.property)
    have he : linear_fixed_submodule (Y.subgroupOf J) τ = A := by
      ext v
      exact ⟨fun h y hy => h ⟨y, hYJ hy⟩ hy, fun h y hy => h y.val hy⟩
    rw [he] at hfix
    exact fun g hg => ⟨hfix ⟨g, hg⟩, hfix ⟨g⁻¹, J.inv_mem hg⟩⟩
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  refine split_prime_power_total_comparison_of_scalar_three_space_and_proper_subgroup hc Y ρ L
    (fun g _ => hL g) hi hQ ψ hψ S hYS hS ?_
  intro J
  dsimp only
  by_cases hJ : J ≤ S
  · rw [if_pos hJ]
    let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    have hb := split_projection_fiber_bound_of_one_dimensional_blocks_in_three
      hG hc Y ρ L (fun g _ => hL g) hi hQ hm J
    dsimp only at hb
    rwa [if_pos (show J ≤ linearSubspaceStabilizer ρ L from fun g _ => ⟨hL g, hL g⁻¹⟩)] at hb
  · rw [if_neg hJ]
    by_cases hYJ : Y ≤ J
    · let τ := (extensionFieldUnitAction F F F).comp (χ.comp J.subtype)
      exact split_projection_fiber_le_submodules_of_irreducible_plane_active_bottom hG hc Y ρ L hL hi J
        e (σ.comp J.subtype) τ (fun j v => he j.val v) (fun U hU => by
          by_contra! h
          exact hJ (hred J hYJ U h.1 h.2 (fun g hg => hU ⟨g, hg⟩))) hβ
    · have hEmpty : IsEmpty {K : {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) //
            splitCoordinateSubgroup Y ρ L (fun g _ => hL g) ≤ K} //
          K.val.map SemidirectProduct.rightHom = J} :=
        ⟨fun K => hYJ (K.property ▸ (splitIntervalCoordinates Y ρ L (fun g _ => hL g) K.val).property.1)⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _

/-- If the bottom-fixed plane is zero, averaging separates the line
from the plane in every invariant intersection. -/
theorem split_prime_power_total_comparison_three_of_zero_bottom_fixed_plane
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (e : (V ⧸ L) ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    (σ : G →* (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (hA : linear_fixed_submodule Y σ = ⊥) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let U := F × F
  let A := linear_fixed_submodule Y (quotientModuleAction ρ L hL)
  have hv (v : V ⧸ L) (h : v ∈ A) : (e v).1 = 0 := by
    have hh : (e v).1 ∈ linear_fixed_submodule Y σ := by
      intro g hg
      exact congrArg Prod.fst ((he g v).symm.trans (congrArg e (h g hg)))
    rwa [hA, Submodule.mem_bot] at hh
  by_cases hχY : χ.comp Y.subtype = 1
  swap
  · have hA₀ : A = ⊥ := by
      apply bot_unique
      intro v h
      have hs := (mem_scalar_fixed_line_iff χ Y (e v).2).mpr fun g hg =>
        congrArg Prod.snd ((he g v).symm.trans (congrArg e (h g hg)))
      rw [if_neg hχY, Submodule.mem_bot] at hs
      rw [Submodule.mem_bot]
      apply e.injective
      rw [map_zero]
      exact Prod.ext (hv v h) hs
    exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance,
      split_prime_power_total_comparison_of_invariant_fixed_eq_bot hG hc Y ρ L hL hi hA₀⟩
  refine split_prime_power_total_comparison_three_of_bottom_fixed_on_split_line hG hc Y ρ L hL hi e hv ?_
  intro D hD
  let : Fintype Y := Fintype.ofFinite _
  let f := e.toLinearMap.comp L.mkQ
  let W := D.map f
  let π := (LinearMap.snd F U F).comp f
  have hn := pgroup_subgroup_card_cast_ne_zero hG hc Y
  have hg (g : Y) (v : V) : π (ρ g.val v) = π v := by
    change (e (L.mkQ (ρ g.val v))).2 = (e (L.mkQ v)).2
    rw [← quotientModuleAction_mkQ ρ L hL, he]
    have h : χ g.val = 1 := DFunLike.congr_fun hχY g
    simp [h]
  change W = (W.comap (LinearMap.inl F U F)).prod (W.comap (LinearMap.inr F U F))
  apply le_antisymm
  · intro v hvW
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hvW
    let y := subgroup_average Y ρ x
    have hy : y ∈ D := subgroup_average_mem Y ρ D hD hx
    have hAy : L.mkQ y ∈ A := by
      intro g hg
      rw [quotientModuleAction_mkQ, subgroup_average_fixed Y ρ x ⟨g, hg⟩]
    have he₁ : (f y).1 = 0 := hv (L.mkQ y) hAy
    have he₂ : (f y).2 = (f x).2 := by
      change π (subgroup_average Y ρ x) = π x
      rw [subgroup_average_apply, map_smul, map_sum]
      simp only [hg, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F,
        smul_smul, inv_mul_cancel₀ hn, one_smul]
    have hmem : (0, (f x).2) ∈ W :=
      Submodule.mem_map.mpr ⟨y, hy, Prod.ext he₁ he₂⟩
    refine ⟨?_, hmem⟩
    change ((f x).1, 0) ∈ W
    simpa [Prod.sub_def] using W.sub_mem (Submodule.mem_map.mpr ⟨x, hx, rfl⟩) hmem
  · intro v hv
    have h := W.add_mem (show (v.1, 0) ∈ W from hv.1) (show (0, v.2) ∈ W from hv.2)
    simpa [Prod.add_def] using h

/-- For invariant bottom in binary relative dimension three, all plane
and line actions admit an exact-index comparison. -/
theorem split_prime_power_total_comparison_three_of_invariant_binary
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod 2) = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases split_prime_power_total_comparison_three_binary_or_active_noncommuting_plane hG hc Y ρ L hL hi hd hm with
    h | ⟨e, σ, χ, he, hirr, _, hY⟩
  · exact h
  · by_cases hA : linear_fixed_submodule Y σ = ⊥
    · exact split_prime_power_total_comparison_three_of_zero_bottom_fixed_plane hG hc Y ρ L hL hi e σ χ he hA
    · exact split_prime_power_total_comparison_three_of_active_plane_bottom_fixed_line
        hG hc Y ρ L hL hi hm e σ χ he hirr hY hA

/-- At projected prime two, the relative three-dimensional
order-one comparison holds through Sylow restriction. -/
theorem coprime_prime_power_total_comparison_three_of_one_dimensional_blocks_binary
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = 2 ^ a) (hc : p.Coprime 2)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 3)
    (hm : orderOf (p : ZMod 2) = 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = 2 ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  by_cases hst : linearSubspaceStabilizer ρ L = ⊤
  swap
  · exact coprime_prime_power_total_comparison_three_of_one_dimensional_blocks_of_proper_stabilizer
      S B hi hc hd hm P hst
  have hLg (g : P) : ∀ v ∈ L, ρ g v ∈ L :=
    (show g ∈ linearSubspaceStabilizer ρ L from hst.symm ▸ Subgroup.mem_top g).1
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_three_of_invariant_binary
      P.isPGroup' hc Y ρ L hLg hy hd hm
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- Coordinate permutations act on the diagonal units by reindexing. -/
def coordinatePermutationAction (ι H : Type*) [Group H] : Equiv.Perm ι →* MulAut (ι → H) where
  toFun π :=
    { toFun := fun x i => x (π.symm i)
      invFun := fun x i => x (π i)
      left_inv := by intro x; funext i; simp
      right_inv := by intro x; funext i; simp
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' := fun _ _ => rfl

/-- Diagonal multiplication and coordinate permutation give a monomial
linear action on the coordinate vector space. -/
def monomialLinearAction (ι F : Type*) [Field F] :
    ((ι → Fˣ) ⋊[coordinatePermutationAction ι Fˣ] Equiv.Perm ι) →* (ι → F) ≃ₗ[F] (ι → F) where
  toFun g :=
    { toFun := fun v i => (g.left i : F) * v (g.right.symm i)
      invFun := fun v i => (↑((g.left (g.right i))⁻¹) : F) * v (g.right i)
      left_inv := by
        intro v
        funext i
        simp only [Equiv.symm_apply_apply, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := by
        intro v
        funext i
        simp only [Equiv.apply_symm_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      map_add' := by intro v w; funext i; exact mul_add _ _ _
      map_smul' := by intro c v; funext i; exact mul_left_comm _ _ _ }
  map_one' := by
    apply LinearEquiv.ext
    intro v
    funext i
    change (1 : F) * v i = v i
    exact one_mul _
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro v
    funext i
    change (↑(g.left i * h.left (g.right.symm i)) : F) * v (h.right.symm (g.right.symm i)) =
      (g.left i : F) * ((h.left (g.right.symm i) : F) * v (h.right.symm (g.right.symm i)))
    rw [Units.val_mul, mul_assoc]

theorem monomialLinearAction_injective (ι F : Type*) [Field F] :
    Function.Injective (monomialLinearAction ι F) := by
  classical
  intro g h he
  have hc : g.left = h.left := by
    funext i
    apply Units.ext
    have hh := congrFun (DFunLike.congr_fun he (fun _ => 1)) i
    change (g.left i : F) * 1 = (h.left i : F) * 1 at hh
    simpa only [mul_one] using hh
  have hp : g.right.symm = h.right.symm := by
    ext i
    by_contra hn
    let v (k : ι) : F := if k = g.right.symm i then 1 else 0
    have hh := congrFun (DFunLike.congr_fun he v) i
    change (g.left i : F) * v (g.right.symm i) = (h.left i : F) * v (h.right.symm i) at hh
    rw [hc] at hh
    simp only [v, if_pos rfl, if_neg (Ne.symm hn), mul_one, mul_zero] at hh
    exact (h.left i).ne_zero hh
  exact SemidirectProduct.ext hc (congrArg Equiv.symm hp)

/-- The diagonal units account for the ternary Sylow order up to one factor of three. -/
theorem factorization_card_linearAut_three_of_order_one_at_three {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Finite V] [Module (ZMod p) V] (hc : p.Coprime 3)
    (hd : Module.finrank (ZMod p) V = 3) (hm : orderOf (p : ZMod 3) = 1) :
    (Nat.card (V ≃ₗ[ZMod p] V)).factorization 3 = ((p - 1) ^ 3).factorization 3 + 1 := by
  have hp := (Fact.out : p.Prime).one_lt
  have hq : Nat.Prime 3 := Nat.prime_three
  have hqp := hq.coprime_iff_not_dvd.mp hc.symm
  have hpq : (p : ZMod 3) = 1 := orderOf_eq_one_iff.mp hm
  have hsum₂ : ¬ 3 ∣ p + 1 := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff (p + 1) 3).mpr h
    rw [Nat.cast_add, hpq, Nat.cast_one] at hh
    have hz : (2 : ZMod 3) = 0 := by
      convert hh using 1; ring
    exact (by decide : ¬ 3 ∣ 2) ((ZMod.natCast_eq_zero_iff 2 3).mp hz)
  have hsum₃ := factorization_three_cyclotomic_at_three hm
  have hmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
      (x * y).factorization 3 = x.factorization 3 + y.factorization 3 := by
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
  have hn : p - 1 ≠ 0 := by omega
  have h₂ : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    rw [Nat.mul_sub_right_distrib, mul_add, mul_one, one_mul, pow_two]
    omega
  have h₃ : p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1) := by
    rw [Nat.mul_sub_right_distrib, one_mul]
    have h : p * (p ^ 2 + p + 1) = p ^ 3 + p ^ 2 + p := by ring
    rw [h]
    omega
  have hf (i : ℕ) (hi : i < 3) :
      (p ^ 3 - p ^ i).factorization 3 = (p ^ (3 - i) - 1).factorization 3 := by
    have he : p ^ 3 - p ^ i = p ^ i * (p ^ (3 - i) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hi.le]
    have hp₀ : p ≠ 0 := by omega
    rw [he, hmul (pow_ne_zero _ hp₀) (by
        exact (Nat.sub_pos_of_lt (one_lt_pow₀ hp (by omega : 3 - i ≠ 0))).ne'),
      Nat.factorization_eq_zero_of_not_dvd (fun h => hqp (hq.dvd_of_dvd_pow h)), zero_add]
  have h0 (i : ℕ) (hi : i < 3) : p ^ 3 - p ^ i ≠ 0 :=
    (Nat.sub_pos_of_lt ((pow_lt_pow_iff_right₀ hp).mpr hi)).ne'
  rw [card_prime_linearAut, hd, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_zero, mul_one]
  change ((p ^ 3 - p ^ 0) * ((p ^ 3 - p ^ 1) * (p ^ 3 - p ^ 2))).factorization 3 = _
  rw [hmul (h0 0 (by decide)) (mul_ne_zero (h0 1 (by decide)) (h0 2 (by decide))),
    hmul (h0 1 (by decide)) (h0 2 (by decide)), hf 0 (by decide), hf 1 (by decide), hf 2 (by decide)]
  change (p ^ 3 - 1).factorization 3 + ((p ^ 2 - 1).factorization 3 + (p ^ 1 - 1).factorization 3) = _
  rw [h₃, h₂, pow_one, hmul hn (by omega), hmul hn (by omega),
    hsum₃, Nat.factorization_eq_zero_of_not_dvd hsum₂, add_zero,
    Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  omega

/-- If the monomial subgroup contains a Sylow subgroup, the action is conjugate to monomial form. -/
theorem exists_monomial_form_of_full_monomial_factorization {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q n : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hd : Module.finrank (ZMod p) V = n)
    (ρ : G →* V ≃ₗ[ZMod p] V)
    (hfactor : (Nat.card (V ≃ₗ[ZMod p] V)).factorization q =
      ((p - 1) ^ n * n.factorial).factorization q) :
    let F := ZMod p
    let H := (Fin n → Fˣ) ⋊[coordinatePermutationAction (Fin n) Fˣ] Equiv.Perm (Fin n)
    ∃ (e : V ≃ₗ[F] (Fin n → F)) (mρ : G →* H),
      ∀ g v k, e (ρ g v) k = ((mρ g).left k : F) * e v ((mρ g).right.symm k) := by
  let F := ZMod p
  let H := (Fin n → Fˣ) ⋊[coordinatePermutationAction (Fin n) Fˣ] Equiv.Perm (Fin n)
  let A := V ≃ₗ[F] V
  have he : Module.finrank F (Fin n → F) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let e : V ≃ₗ[F] (Fin n → F) := LinearEquiv.ofFinrankEq _ _ (hd.trans he.symm)
  let a := monomialLinearAction (Fin n) F
  let f : H →* A :=
    { toFun := fun u => (e.trans (a u)).trans e.symm
      map_one' := by
        apply LinearEquiv.ext
        intro v
        change e.symm (a 1 (e v)) = v
        rw [map_one]
        exact e.symm_apply_apply _
      map_mul' := by
        intro u w
        apply LinearEquiv.ext
        intro v
        change e.symm (a (u * w) (e v)) =
          e.symm (a u (e (e.symm (a w (e v)))))
        rw [e.apply_symm_apply, map_mul]
        rfl }
  have hf : Function.Injective f := by
    intro x y heq
    apply monomialLinearAction_injective (Fin n) F
    apply LinearEquiv.ext
    intro v
    have hh := DFunLike.congr_fun heq (e.symm v)
    change e.symm (a x (e (e.symm v))) = e.symm (a y (e (e.symm v))) at hh
    simpa only [e.apply_symm_apply] using e.symm.injective hh
  let : Finite A := Finite.of_injective (fun a : A => (a : V → V)) DFunLike.coe_injective
  let : Finite H := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let P : Sylow q H := Classical.choice inferInstance
  let M := (P : Subgroup H).map f
  let eP := (P : Subgroup H).equivMapOfInjective f hf
  have hH : Nat.card H = (p - 1) ^ n * n.factorial := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_fun, Nat.card_fin,
      Nat.card_units, Nat.card_eq_fintype_card (α := F), ZMod.card,
      Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin]
  have hM : Nat.card M = q ^ (Nat.card A).factorization q := by
    rw [← Nat.card_congr eP.toEquiv, P.card_eq_multiplicity, hH, ← hfactor]
  let S := Sylow.ofCard M hM
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  obtain ⟨T, hT⟩ := (hG.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨c, hconj⟩ := MulAction.exists_smul_eq A T S
  let t : G →* M := ((MulAut.conj c).toMonoidHom.comp ρ).codRestrict M (fun g => by
    have hg : (MulAut.conj c) (ρ g) ∈ ((c • T : Sylow q A) : Subgroup A) := by
      rw [Sylow.coe_subgroup_smul]
      exact Subgroup.smul_mem_pointwise_smul_iff.mpr (hT ⟨g, rfl⟩)
    rw [hconj] at hg
    exact hg)
  let mρ := (P : Subgroup H).subtype.comp (eP.symm.toMonoidHom.comp t)
  refine ⟨c.trans e, mρ, fun g v k => ?_⟩
  have hh : f (mρ g) = (MulAut.conj c) (ρ g) :=
    congrArg Subtype.val (eP.apply_symm_apply (t g))
  have hv := DFunLike.congr_fun hh (c v)
  change e.symm (a (mρ g) (e (c v))) = c (ρ g (c.symm (c v))) at hv
  rw [c.symm_apply_apply] at hv
  change e (c (ρ g v)) k = (↑((mρ g).left k) : F) * e (c v) ((mρ g).right.symm k)
  have hh' := (congrFun (congrArg e hv) k).symm
  rw [e.apply_symm_apply] at hh'
  exact hh'

/-- A ternary order-one action on a three-space is conjugate to a monomial action. -/
theorem exists_monomial_form_of_three_dimensional_ternary_action {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 3 G) (hc : p.Coprime 3)
    (hd : Module.finrank (ZMod p) V = 3) (hm : orderOf (p : ZMod 3) = 1)
    (ρ : G →* V ≃ₗ[ZMod p] V) :
    let F := ZMod p
    let H := (Fin 3 → Fˣ) ⋊[coordinatePermutationAction (Fin 3) Fˣ] Equiv.Perm (Fin 3)
    ∃ (e : V ≃ₗ[F] (Fin 3 → F)) (mρ : G →* H),
      ∀ g v k, e (ρ g v) k = ((mρ g).left k : F) * e v ((mρ g).right.symm k) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply exists_monomial_form_of_full_monomial_factorization hG hd ρ
  have h6 : (6 : ℕ).factorization 3 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
      Nat.prime_three.factorization_self, zero_add]
  rw [factorization_card_linearAut_three_of_order_one_at_three hc hd hm]
  change ((p - 1) ^ 3).factorization 3 + 1 = ((p - 1) ^ 3 * 6).factorization 3
  rw [Nat.factorization_mul (pow_ne_zero _ (by have := (Fact.out : p.Prime).one_lt; omega)) (by decide),
    Finsupp.add_apply, h6]

/-- For order one in dimension four at projected prime three, the
permutation group supplies the full geometric-sum contribution. -/
theorem factorization_card_linearAut_four_at_three {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Finite V] [Module (ZMod p) V] (hc : p.Coprime 3)
    (hd : Module.finrank (ZMod p) V = 4) (hm : orderOf (p : ZMod 3) = 1) :
    (Nat.card (V ≃ₗ[ZMod p] V)).factorization 3 = ((p - 1) ^ 4 * (4 : ℕ).factorial).factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let s (k : ℕ) := ∑ i ∈ Finset.range k, p ^ i
  have hpq : (p : ZMod 3) = 1 := orderOf_eq_one_iff.mp hm
  have hs (k : ℕ) (hk : ¬ 3 ∣ k) : (s k).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hh := (ZMod.natCast_eq_zero_iff (s k) 3).mpr h
    have he : (s k : ZMod 3) = k := by
      dsimp [s]
      push_cast
      simp [hpq]
    rw [he] at hh
    exact hk ((ZMod.natCast_eq_zero_iff k 3).mp hh)
  have h₃ : (s 3).factorization 3 = 1 := by
    have he : s 3 = p ^ 2 + p + 1 := by
      dsimp [s]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    rw [he, factorization_three_cyclotomic_at_three hm]
  rw [factorization_card_linearAut_eq_sum_geometric hc hd, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change ((p - 1) ^ 4).factorization 3 +
    ((s 4).factorization 3 + ((s 3).factorization 3 + ((s 2).factorization 3 + ((s 1).factorization 3 + 0)))) = _
  rw [hs 4 (by decide), h₃, hs 2 (by decide), hs 1 (by decide), add_zero, add_zero, add_zero, zero_add]
  have h24 : (24 : ℕ).factorization 3 = 1 := by
    rw [show (24 : ℕ) = 8 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 8),
      Nat.prime_three.factorization_self, zero_add]
  change _ = ((p - 1) ^ 4 * 24).factorization 3
  rw [Nat.factorization_mul (pow_ne_zero _ (by have := (Fact.out : p.Prime).one_lt; omega)) (by decide),
    Finsupp.add_apply, h24]

/-- At projected prime three, order-one actions on four-spaces have monomial form. -/
theorem exists_monomial_form_of_four_dimensional_ternary_action {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 3 G) (hc : p.Coprime 3)
    (hd : Module.finrank (ZMod p) V = 4) (hm : orderOf (p : ZMod 3) = 1)
    (ρ : G →* V ≃ₗ[ZMod p] V) :
    let F := ZMod p
    let H := (Fin 4 → Fˣ) ⋊[coordinatePermutationAction (Fin 4) Fˣ] Equiv.Perm (Fin 4)
    ∃ (e : V ≃ₗ[F] (Fin 4 → F)) (mρ : G →* H),
      ∀ g v k, e (ρ g v) k = ((mρ g).left k : F) * e v ((mρ g).right.symm k) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact exists_monomial_form_of_full_monomial_factorization hG hd ρ
    (factorization_card_linearAut_four_at_three hc hd hm)

/-- A ternary action on the three coordinates has a diagonal kernel of
index one or three. -/
theorem index_kernel_of_three_coordinate_permutation_action {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup 3 G) (π : G →* Equiv.Perm (Fin 3)) :
    π.ker.index = 1 ∨ π.ker.index = 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P := π.range
  have hp := hG.of_surjective π.rangeRestrict π.rangeRestrict_surjective
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have hle : Nat.card P ≤ 6 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hcard
  change Nat.card π.range ≤ 6 at hle
  have hn' : n ≤ 1 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ n by omega)
    rw [← hn] at hh
    omega
  rw [Subgroup.index_ker, hn]
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem three_coordinate_cycle :
    ∀ π : Equiv.Perm (Fin 3), π ^ 3 = 1 → π ≠ 1 →
      ∀ i : Fin 3, i = 0 ∨ i = π 0 ∨ i = π (π 0) := by decide

/-- Every eigenspace of a monomial coordinate 3-cycle has dimension at most one. -/
theorem finrank_eigenspace_le_one_of_ternary_monomial_cycle {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 3 G) (ρ : G →* V ≃ₗ[ZMod p] V) (g : G) (c : ZMod p)
    (e : V ≃ₗ[ZMod p] (Fin 3 → ZMod p))
    (mρ : G →* ((Fin 3 → (ZMod p)ˣ) ⋊[coordinatePermutationAction (Fin 3) (ZMod p)ˣ]
      Equiv.Perm (Fin 3)))
    (he : ∀ g v k, e (ρ g v) k = ((mρ g).left k : ZMod p) * e v ((mρ g).right.symm k))
    (hπ : (mρ g).right ≠ 1) :
    Module.finrank (ZMod p) ((ρ g).toLinearMap - c • LinearMap.id).ker ≤ 1 := by
  let F := ZMod p
  let A := ((ρ g).toLinearMap - c • LinearMap.id).ker
  let f : A →ₗ[F] F := (LinearMap.proj 0).comp (e.toLinearMap.comp A.subtype)
  let π := (mρ g).right.symm
  let πρ := SemidirectProduct.rightHom.comp mρ
  let t := πρ.rangeRestrict g⁻¹
  have ht : t.val = π := by
    change πρ g⁻¹ = (πρ g)⁻¹
    rw [map_inv]
  have hcard : Nat.card πρ.range = 1 ∨ Nat.card πρ.range = 3 := by
    rw [← Subgroup.index_ker]
    exact index_kernel_of_three_coordinate_permutation_action hG πρ
  have hπ₃ : π ^ 3 = 1 := by
    have hh : t ^ Nat.card πρ.range = 1 := pow_card_eq_one'
    rcases hcard with h | h <;> rw [h] at hh
    · have hπ₁ : π = 1 := ht ▸ congrArg Subtype.val (by simpa only [pow_one] using hh : t = 1)
      rw [hπ₁, one_pow]
    · exact ht ▸ congrArg Subtype.val hh
  have hπ₁ : π ≠ 1 := by
    intro h
    have hh := congrArg Equiv.symm h
    exact hπ hh
  have hf : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    apply e.injective
    funext k
    have he₀ : e x.val 0 = e y.val 0 := heq
    have hh (i : Fin 3) (hi : e x.val i = e y.val i) : e x.val (π i) = e y.val (π i) := by
      have heigen (v : A) : ρ g v.val = c • v.val := by
        have h := v.property
        change ρ g v.val - c • v.val = 0 at h
        exact sub_eq_zero.mp h
      have hh' (v : A) : ((mρ g).left i : F) * e v.val (π i) = c * e v.val i := by
        have hr := he g v.val i
        rw [heigen v, map_smul] at hr
        exact hr.symm
      exact mul_left_cancel₀ (Units.ne_zero ((mρ g).left i))
        ((hh' x).trans ((congrArg (c * ·) hi).trans (hh' y).symm))
    rcases three_coordinate_cycle π hπ₃ hπ₁ k with rfl | rfl | rfl
    · exact he₀
    · exact hh 0 he₀
    · exact hh (π 0) (hh 0 he₀)
  simpa using f.finrank_le_finrank_of_injective hf

/-- A nontrivial ternary coordinate permutation leaves at most a line
of fixed vectors in the monomial coefficient space. -/
theorem finrank_fixed_le_one_of_nondiagonal_ternary_projection {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 3 G) (ρ : G →* V ≃ₗ[ZMod p] V) (J : Subgroup G)
    (e : V ≃ₗ[ZMod p] (Fin 3 → ZMod p))
    (mρ : G →* ((Fin 3 → (ZMod p)ˣ) ⋊[coordinatePermutationAction (Fin 3) (ZMod p)ˣ]
      Equiv.Perm (Fin 3)))
    (he : ∀ g v k, e (ρ g v) k = ((mρ g).left k : ZMod p) * e v ((mρ g).right.symm k))
    (hJ : ∃ g ∈ J, (mρ g).right ≠ 1) :
    Module.finrank (ZMod p) (linear_fixed_submodule J ρ) ≤ 1 := by
  obtain ⟨g, hg, hπ⟩ := hJ
  apply (Submodule.finrank_mono (show linear_fixed_submodule J ρ ≤
      ((ρ g).toLinearMap - (1 : ZMod p) • LinearMap.id).ker from ?_)).trans
    (finrank_eigenspace_le_one_of_ternary_monomial_cycle hG ρ g 1 e mρ he hπ)
  intro v hv
  change ρ g v - (1 : ZMod p) • v = 0
  rw [hv g hg, one_smul, sub_self]

/-- Adding a coordinate to a three-space gives enough subspaces to absorb
the weights of three moving lines. -/
theorem three_line_weight_le_card_submodules_finrank_four {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = 4) :
    p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p) ≤ Nat.card (Submodule (ZMod p) V) := by
  classical
  let F := ZMod p
  let U := Fin 3 → F
  let I := Submodule F U
  let : Fintype I := Fintype.ofFinite _
  have hU : Module.finrank F U = 3 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hprod : Module.finrank F (U × F) = Module.finrank F V := by
    rw [Module.finrank_prod, hU, Module.finrank_self F, hd]
  let e := LinearEquiv.ofFinrankEq _ _ hprod
  obtain ⟨hl, hp⟩ := projective_plane_le_card_lines_and_planes_finrank_three (V := U) (p := p) hU
  have hcard (D : I) : Nat.card (U ⧸ D) = p ^ (3 - Module.finrank F D) := by
    let : Finite (U ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
    let : Fintype (U ⧸ D) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    have hd := D.finrank_quotient_add_finrank
    rw [hU] at hd
    rw [show Module.finrank F (U ⧸ D) = 3 - Module.finrank F D by omega]
  have hw (D : I) : (if Module.finrank F D = 1 then p ^ 2 else 0) +
      (if Module.finrank F D = 2 then p else 0) + (if D = ⊥ then p ^ 3 else 0) ≤
      Nat.card (U ⧸ D) := by
    rw [hcard]
    by_cases hz : D = ⊥
    · have hzero : Module.finrank F D = 0 := Submodule.finrank_eq_zero.mpr hz
      simp [hz, hzero]
    by_cases h₁ : Module.finrank F D = 1
    · simp [hz, h₁]
    by_cases h₂ : Module.finrank F D = 2
    · simp [hz, h₂]
    · simp [hz, h₁, h₂]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun D _ => hw D)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_ite_eq' (⊥ : I) (fun _ => p ^ 3)] at hsum
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, Nat.cast_id] at hsum
  have htotal := card_submodule_prod_field_ge_coset_sum (F := F) (V := U)
  have htransport : Nat.card (Submodule F (U × F)) = Nat.card (Submodule F V) :=
    Nat.card_congr (Submodule.orderIsoMapComap e).toEquiv
  change _ ≤ Nat.card (Submodule F (U × F)) at htotal
  rw [htransport] at htotal
  change Nat.card I + (∑ D : I, Nat.card (U ⧸ D)) ≤ Nat.card (Submodule F V) at htotal
  have hpos : 1 ≤ Nat.card I := Nat.card_pos
  change p ^ 2 + p + 1 ≤ Nat.card {D : I // Module.finrank F D = 1} at hl
  change p ^ 2 + p + 1 ≤ Nat.card {D : I // Module.finrank F D = 2} at hp
  change _ ≤ Nat.card (Submodule F V)
  have h₁ := Nat.mul_le_mul_right (p ^ 2) hl
  have h₂ := Nat.mul_le_mul_right p hp
  rw [Nat.mul_add]
  omega

/-- Two moving lines in relative dimension four fit the coefficient subspace count. -/
theorem split_projection_fiber_le_of_two_moving_lines_in_four {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod q) = 1)
    (J : Subgroup G) [Fintype (⊤ : Subgroup J)]
    (hW : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker = 2) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let A := linear_fixed_submodule (⊤ : Subgroup J) τ
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have he := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
  change Module.finrank F A + _ = Module.finrank F (V ⧸ M) at he
  rw [hW] at he
  have hdim := finrank_quotient_le_of_le (le_invariantSpan (ρ.comp J.subtype) L)
  change Module.finrank F (V ⧸ M) ≤ Module.finrank F (V ⧸ L) at hdim
  rw [hd] at hdim
  have hA := card_submodule_le_prime_add_three_of_finrank_le_two (p := p) (V := A) (show Module.finrank F A ≤ 2 by omega)
  have hs := split_projection_coordinate_sum_le_of_two_moving_blocks hG hc Y ρ L J
    (by omega) (by rw [hm, mul_one]; exact hW)
  change _ ≤ Nat.card (Submodule F A) *
    (p ^ (2 * orderOf (p : ZMod q)) + 1 + (p ^ orderOf (p : ZMod q) + 1) * p ^ orderOf (p : ZMod q)) at hs
  rw [hm, mul_one, pow_one] at hs
  have hpow : (p + 3) * (p ^ 2 + 1 + (p + 1) * p) ≤
      p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p) := by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
    nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 4)]
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
  exact hs.trans ((Nat.mul_le_mul_right _ hA).trans
    (hpow.trans (three_line_weight_le_card_submodules_finrank_four hd)))

/-- Three moving lines with zero fixed space fit the central count in relative dimension four. -/
theorem split_projection_coordinate_sum_le_of_three_moving_lines_without_fixed_space_in_four {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (J : Subgroup G) [Fintype (⊤ : Subgroup J)]
    [Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}]
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod q) = 1)
    (hw : Module.finrank (ZMod p)
      (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker = 3)
    (ha : linear_fixed_submodule (⊤ : Subgroup J) (saturatedProjectionAction ρ L J) = ⊥) :
    (∑ z : {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J},
      splitCoordinateMultiplicity Y ρ L z.val) ≤ Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let A := linear_fixed_submodule (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Subsingleton A := by
    rw [show A = ⊥ from ha]
    infer_instance
  have hA : Nat.card (Submodule F A) = 1 := Nat.card_unique
  have hs := split_projection_coordinate_sum_le_of_three_moving_blocks hG hc Y ρ L J
    (by omega) (by rw [hm, mul_one]; exact hw)
  change _ ≤ Nat.card (Submodule F A) *
    (p ^ (3 * orderOf (p : ZMod q)) + 1 +
      (p ^ (2 * orderOf (p : ZMod q)) + p ^ orderOf (p : ZMod q) + 1) *
      (p ^ (2 * orderOf (p : ZMod q)) + p ^ orderOf (p : ZMod q))) at hs
  rw [hA, hm, mul_one, mul_one, pow_one, one_mul] at hs
  exact hs.trans (three_line_weight_le_card_submodules_finrank_four hd)

/-- A projection that moves the bottom intersection in relative dimension four
fits the central coefficient count. -/
theorem split_projection_fiber_le_of_nonstabilizing_projection_in_four {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod q) = 1)
    (J : Subgroup G) (hJ : ¬ J ≤ linearSubspaceStabilizer ρ L) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  let F := ZMod p
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ L
  let τ := saturatedProjectionAction ρ L J
  let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule (⊤ : Subgroup J) τ
  have hl : L ≤ M := le_invariantSpan σ L
  have hne : L ≠ M := by
    intro he
    apply hJ
    intro g hg
    have hh (g : J) : ∀ v ∈ L, ρ g.val v ∈ L :=
      fun v hv => he.symm ▸ invariantSpan_invariant σ L g v (hl hv)
    exact ⟨hh ⟨g, hg⟩, hh ⟨g⁻¹, J.inv_mem hg⟩⟩
  have hlt : Module.finrank F L < Module.finrank F M :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl hne)
  have hLq := L.finrank_quotient_add_finrank
  have hMq := M.finrank_quotient_add_finrank
  change Module.finrank F (V ⧸ L) + Module.finrank F L = Module.finrank F V at hLq
  change Module.finrank F (V ⧸ M) + Module.finrank F M = Module.finrank F V at hMq
  change Module.finrank F (V ⧸ L) = 4 at hd
  have hs : Module.finrank F (V ⧸ M) ≤ 3 := by omega
  have hw : Module.finrank F W ≤ 3 := (Submodule.finrank_le W).trans hs
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have hcases : Module.finrank F W = 0 ∨ Module.finrank F W = 1 ∨
      Module.finrank F W = 2 ∨ Module.finrank F W = 3 := by omega
  rcases hcases with h | h | h | h
  · have hker := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
    have hτ : τ = 1 := by
      have hfix (v : V ⧸ M) : subgroup_average (⊤ : Subgroup J) τ v = v :=
        hker (subgroup_average_eq_self_of_fixed _ τ hr _ (subgroup_average_fixed _ τ v))
      ext g v
      change τ g v = v
      have hh := subgroup_average_fixed (⊤ : Subgroup J) τ v ⟨g, Subgroup.mem_top g⟩
      change τ g (subgroup_average (⊤ : Subgroup J) τ v) =
        subgroup_average (⊤ : Subgroup J) τ v at hh
      rwa [hfix] at hh
    dsimp only
    rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
    exact split_inactive_projection_coordinate_sum_le Y ρ L J hτ
  · dsimp only
    rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
    exact split_projection_coordinate_sum_le_of_one_moving_line hG hc Y ρ L ((by decide : 3 ≤ 4).trans hd.ge) hm J h
  · exact split_projection_fiber_le_of_two_moving_lines_in_four hp hG hc Y ρ L hL hi hd hm J h
  · have he := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
    change Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) at he
    have ha : A = ⊥ := Submodule.finrank_eq_zero.mp (show Module.finrank F A = 0 by omega)
    dsimp only
    rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
    exact split_projection_coordinate_sum_le_of_three_moving_lines_without_fixed_space_in_four
      hG hc Y ρ L J hd hm h ha

/-- A ternary action on the four coordinates has a diagonal kernel of
index one or three. -/
theorem index_kernel_of_four_coordinate_permutation_action {G : Type*}
    [Group G] [Finite G] (hG : IsPGroup 3 G) (π : G →* Equiv.Perm (Fin 4)) :
    π.ker.index = 1 ∨ π.ker.index = 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P := π.range
  have hp := hG.of_surjective π.rangeRestrict π.rangeRestrict_surjective
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  have hcard : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have hdvd : Nat.card P ∣ 24 := hcard ▸ π.range.card_subgroup_dvd_card
  have hn' : n ≤ 1 := by
    by_contra! h
    have hd : 9 ∣ 24 := (pow_dvd_pow 3 (show 2 ≤ n by omega)).trans (hn ▸ hdvd)
    exact (by decide : ¬ 9 ∣ 24) hd
  rw [Subgroup.index_ker, hn]
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem four_coordinate_cycle :
    ∀ π : Equiv.Perm (Fin 4), π ^ 3 = 1 → π ≠ 1 →
      ∃ i j : Fin 4, ∀ k : Fin 4, k = i ∨ k = π i ∨ k = π (π i) ∨ k = j := by decide

/-- Every eigenspace of a monomial 3-cycle on four coordinates has dimension at most two. -/
theorem finrank_eigenspace_le_two_of_four_coordinate_ternary_cycle {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 3 G) (ρ : G →* V ≃ₗ[ZMod p] V) (g : G) (c : ZMod p)
    (e : V ≃ₗ[ZMod p] (Fin 4 → ZMod p))
    (mρ : G →* ((Fin 4 → (ZMod p)ˣ) ⋊[coordinatePermutationAction (Fin 4) (ZMod p)ˣ]
      Equiv.Perm (Fin 4)))
    (he : ∀ g v k, e (ρ g v) k = ((mρ g).left k : ZMod p) * e v ((mρ g).right.symm k))
    (hπ : (mρ g).right ≠ 1) :
    Module.finrank (ZMod p) ((ρ g).toLinearMap - c • LinearMap.id).ker ≤ 2 := by
  let F := ZMod p
  let A := ((ρ g).toLinearMap - c • LinearMap.id).ker
  let π := (mρ g).right.symm
  let πρ := SemidirectProduct.rightHom.comp mρ
  let t := πρ.rangeRestrict g⁻¹
  have ht : t.val = π := by
    change πρ g⁻¹ = (πρ g)⁻¹
    rw [map_inv]
  have hcard : Nat.card πρ.range = 1 ∨ Nat.card πρ.range = 3 := by
    rw [← Subgroup.index_ker]
    exact index_kernel_of_four_coordinate_permutation_action hG πρ
  have hπ₃ : π ^ 3 = 1 := by
    have hh : t ^ Nat.card πρ.range = 1 := pow_card_eq_one'
    rcases hcard with h | h <;> rw [h] at hh
    · have hπ₁ : π = 1 := ht ▸ congrArg Subtype.val (by simpa only [pow_one] using hh : t = 1)
      rw [hπ₁, one_pow]
    · exact ht ▸ congrArg Subtype.val hh
  have hπ₁ : π ≠ 1 := by
    intro h
    have hh := congrArg Equiv.symm h
    exact hπ hh
  obtain ⟨i, j, horbit⟩ := four_coordinate_cycle π hπ₃ hπ₁
  let f : A →ₗ[F] F × F :=
    ((LinearMap.proj i).comp (e.toLinearMap.comp A.subtype)).prod
      ((LinearMap.proj j).comp (e.toLinearMap.comp A.subtype))
  have hf : Function.Injective f := by
    intro x y heq
    apply Subtype.ext
    apply e.injective
    funext k
    have hi : e x.val i = e y.val i := congrArg Prod.fst heq
    have hj : e x.val j = e y.val j := congrArg Prod.snd heq
    have hh (i : Fin 4) (hi : e x.val i = e y.val i) : e x.val (π i) = e y.val (π i) := by
      have heigen (v : A) : ρ g v.val = c • v.val := by
        have h := v.property
        change ρ g v.val - c • v.val = 0 at h
        exact sub_eq_zero.mp h
      have hh' (v : A) : ((mρ g).left i : F) * e v.val (π i) = c * e v.val i := by
        have hr := he g v.val i
        rw [heigen v, map_smul] at hr
        exact hr.symm
      exact mul_left_cancel₀ (Units.ne_zero ((mρ g).left i))
        ((hh' x).trans ((congrArg (c * ·) hi).trans (hh' y).symm))
    rcases horbit k with rfl | rfl | rfl | rfl
    · exact hi
    · exact hh i hi
    · exact hh (π i) (hh i hi)
    · exact hj
  simpa using f.finrank_le_finrank_of_injective hf

/-- A nontrivial ternary coordinate permutation leaves at most two fixed dimensions
in a monomial four-space. -/
theorem finrank_fixed_le_two_of_nondiagonal_four_coordinate_ternary_projection {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 3 G) (ρ : G →* V ≃ₗ[ZMod p] V) (J : Subgroup G)
    (e : V ≃ₗ[ZMod p] (Fin 4 → ZMod p))
    (mρ : G →* ((Fin 4 → (ZMod p)ˣ) ⋊[coordinatePermutationAction (Fin 4) (ZMod p)ˣ]
      Equiv.Perm (Fin 4)))
    (he : ∀ g v k, e (ρ g v) k = ((mρ g).left k : ZMod p) * e v ((mρ g).right.symm k))
    (hJ : ∃ g ∈ J, (mρ g).right ≠ 1) :
    Module.finrank (ZMod p) (linear_fixed_submodule J ρ) ≤ 2 := by
  obtain ⟨g, hg, hπ⟩ := hJ
  apply (Submodule.finrank_mono (show linear_fixed_submodule J ρ ≤
      ((ρ g).toLinearMap - (1 : ZMod p) • LinearMap.id).ker from ?_)).trans
    (finrank_eigenspace_le_two_of_four_coordinate_ternary_cycle hG ρ g 1 e mρ he hπ)
  intro v hv
  change ρ g v - (1 : ZMod p) • v = 0
  rw [hv g hg, one_smul, sub_self]

/-- For invariant bottom in the ternary order-one three-space, either the
diagonal comparison applies or the monomial form has a diagonal kernel of index three. -/
theorem split_prime_power_total_comparison_three_ternary_or_nondiagonal
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 3 G) (hc : p.Coprime 3) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 3 ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod 3) = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let F := ZMod p
    let H := (Fin 3 → Fˣ) ⋊[coordinatePermutationAction (Fin 3) Fˣ] Equiv.Perm (Fin 3)
    (∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D)) ∨
    (∃ (e : (V ⧸ L) ≃ₗ[F] (Fin 3 → F)) (mρ : G →* H),
      (∀ g v k, e (quotientModuleAction ρ L hL g v) k =
        ((mρ g).left k : F) * e v ((mρ g).right.symm k)) ∧
      (SemidirectProduct.rightHom.comp mρ).ker.index = 3) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  let F := ZMod p
  obtain ⟨e, mρ, he⟩ := exists_monomial_form_of_three_dimensional_ternary_action
    hG hc hd hm (quotientModuleAction ρ L hL)
  let π := SemidirectProduct.rightHom.comp mρ
  rcases index_kernel_of_three_coordinate_permutation_action hG π with h | h
  · have hπ (g : G) : (mρ g).right = 1 :=
      MonoidHom.mem_ker.mp (show g ∈ π.ker from (Subgroup.index_eq_one.mp h).symm ▸ Subgroup.mem_top g)
    let χ (k : Fin 3) : G →* Fˣ :=
      { toFun := fun g => (mρ g).left k
        map_one' := by rw [map_one]; rfl
        map_mul' := fun g h => by
          rw [map_mul]
          change (mρ g).left k * (mρ h).left ((mρ g).right.symm k) =
            (mρ g).left k * (mρ h).left k
          rw [hπ]
          rfl }
    exact Or.inl (split_prime_power_total_comparison_three_of_invariant_diagonal hG hc Y ρ L hL hi hd hm
      e χ (fun g v k => by rw [he, hπ]; rfl))
  · exact Or.inr ⟨e, mρ, he, h⟩

/-- Restrict a linear group action to a stable coefficient subspace. -/
def restrictLinearAction {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) (D : Submodule F V) (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) :
    G →* D ≃ₗ[F] D where
  toFun g :=
    { toFun := fun v => ⟨ρ g v, hD g v v.property⟩
      invFun := fun v => ⟨ρ g⁻¹ v, hD g⁻¹ v v.property⟩
      left_inv := by
        intro v
        apply Subtype.ext
        change ρ g⁻¹ (ρ g v) = v.val
        rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := by
        intro v
        apply Subtype.ext
        change ρ g (ρ g⁻¹ v) = v.val
        rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
      map_add' := fun x y => Subtype.ext ((ρ g).map_add x y)
      map_smul' := fun c x => Subtype.ext ((ρ g).map_smul c x) }
  map_one' := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change ρ 1 v = v.val
    rw [map_one]
    rfl
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change ρ (g * h) v = ρ g (ρ h v)
    rw [map_mul]
    rfl

/-- At odd projected prime and order one, a reducible three-dimensional
coprime action splits into three prime-field scalar lines. -/
theorem exists_three_scalar_characters_of_reducible_odd_action {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q)
    (hd : Module.finrank (ZMod p) V = 3) (hm : orderOf (p : ZMod q) = 1) (hq : q ≠ 2)
    (ρ : G →* V ≃ₗ[ZMod p] V) (U : Submodule (ZMod p) V) (hU₀ : U ≠ ⊥) (hU₁ : U ≠ ⊤)
    (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U) :
    let F := ZMod p
    ∃ (e : V ≃ₗ[F] ((F × F) × F)) (χ₁ χ₂ χ₃ : G →* Fˣ),
      ∀ g v, e (ρ g v) = (((χ₁ g : F) * (e v).1.1, (χ₂ g : F) * (e v).1.2), (χ₃ g : F) * (e v).2) := by
  let F := ZMod p
  obtain ⟨W, hUW, hW⟩ := exists_invariant_complement_of_coprime_action hG hc ρ U hU
  have hpos : 0 < Module.finrank F U :=
    Nat.pos_iff_ne_zero.mpr (fun h => hU₀ (Submodule.finrank_eq_zero.mp h))
  have hlt : Module.finrank F U < 3 := by
    have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hU₁)
    rwa [finrank_top, hd] at h
  have hsum : Module.finrank F U + Module.finrank F W = 3 :=
    (Submodule.finrank_add_eq_of_isCompl hUW).trans hd
  obtain ⟨P, M, hPM, hP, hM, hp, hl⟩ :
      ∃ (P M : Submodule F V), IsCompl P M ∧ (∀ g v, v ∈ P → ρ g v ∈ P) ∧
        (∀ g v, v ∈ M → ρ g v ∈ M) ∧ Module.finrank F P = 2 ∧ Module.finrank F M = 1 := by
    by_cases h : Module.finrank F U = 2
    · exact ⟨U, W, hUW, hU, hW, h, by omega⟩
    · exact ⟨W, U, hUW.symm, hW, hU, by omega, by omega⟩
  let σ := restrictLinearAction ρ P hP
  obtain ⟨eP, χ₁, χ₂, heP⟩ := exists_two_scalar_characters_of_two_dimensional_action_odd hG hc hp hm hq σ
  let eM : M ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (hl.trans (Module.finrank_self F).symm)
  obtain ⟨χ₃, heM⟩ := exists_scalar_character_of_invariant_line ρ M hM eM
  let a := P.prodEquivOfIsCompl M hPM
  let e := a.symm.trans (eP.prodCongr eM)
  refine ⟨e, χ₁, χ₂, χ₃, fun g v => ?_⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := a.surjective v
  let z : P × M := (σ g x, ⟨ρ g y, hM g y y.property⟩)
  have hz : ρ g (a (x, y)) = a z := by
    change ρ g ((x : V) + y) = ρ g x + ρ g y
    rw [map_add]
  rw [hz]
  change (eP (a.symm (a z)).1, eM (a.symm (a z)).2) =
    (((χ₁ g : F) * (eP (a.symm (a (x, y))).1).1, (χ₂ g : F) * (eP (a.symm (a (x, y))).1).2),
      (χ₃ g : F) * eM (a.symm (a (x, y))).2)
  rw [a.symm_apply_apply, a.symm_apply_apply]
  exact Prod.ext (heP g x) (heM g y)

/-- If every eigenspace has dimension at most one, the last coordinate
of a diagonal three-space is separated from both plane coordinates. -/
theorem separated_line_of_small_eigenspaces {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (α : V ≃ₗ[ZMod p] V) (e : V ≃ₗ[ZMod p] ((ZMod p × ZMod p) × ZMod p))
    {c d t : ZMod p} (he : ∀ v, e (α v) = ((c * (e v).1.1, d * (e v).1.2), t * (e v).2))
    (hsmall : Module.finrank (ZMod p) (α.toLinearMap - t • LinearMap.id).ker ≤ 1) :
    t ≠ c ∧ t ≠ d := by
  let F := ZMod p
  let U := F × F
  let W := (α.toLinearMap - t • LinearMap.id).ker
  have hd : Module.finrank F U = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  have hbad (b : Bool) (h : t = if b then d else c) : False := by
    let l : U →ₗ[F] (U × F) :=
      { toFun := fun v => (if b then (0, v.1) else (v.1, 0), v.2)
        map_add' := by
          intro x y
          cases b
          · change ((x.1 + y.1, 0), x.2 + y.2) = ((x.1 + y.1, 0 + 0), x.2 + y.2)
            rw [zero_add]
          · change ((0, x.1 + y.1), x.2 + y.2) = ((0 + 0, x.1 + y.1), x.2 + y.2)
            rw [zero_add]
        map_smul' := by
          intro c v
          cases b
          · change ((c * v.1, 0), c * v.2) = ((c * v.1, c * 0), c * v.2)
            rw [mul_zero]
          · change ((0, c * v.1), c * v.2) = ((c * 0, c * v.1), c * v.2)
            rw [mul_zero] }
    let f := e.symm.toLinearMap.comp l
    have hl : Function.Injective l := by
      intro x y hxy
      have hh : x.2 = y.2 := congrArg (fun v : U × F => v.2) hxy
      apply Prod.ext _ hh
      cases b
      · exact congrArg (fun v : U × F => v.1.1) hxy
      · exact congrArg (fun v : U × F => v.1.2) hxy
    have hW : f.range ≤ W := by
      rintro _ ⟨v, rfl⟩
      change α (e.symm (l v)) - t • e.symm (l v) = 0
      apply sub_eq_zero.mpr
      apply e.injective
      rw [he, map_smul, e.apply_symm_apply]
      cases b
      · change t = c at h
        change ((c * v.1, d * 0), t * v.2) = ((t * v.1, t * 0), t * v.2)
        simp [h]
      · change t = d at h
        change ((c * 0, d * v.1), t * v.2) = ((t * 0, t * v.1), t * v.2)
        simp [h]
    have hf : Function.Injective f := e.symm.injective.comp hl
    have hz := (LinearMap.finrank_range_of_inj hf).symm.trans_le
      ((Submodule.finrank_mono hW).trans hsmall)
    rw [hd] at hz
    omega
  exact ⟨fun h => hbad false h, fun h => hbad true h⟩

/-- Projections that move the ternary coordinates fit the same common
codimension capacity as a separated diagonal line. -/
theorem split_projection_fiber_le_of_nondiagonal_ternary_projection {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 3 G) (hc : p.Coprime 3) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 3 ^ a) (J : Subgroup G)
    (hm : orderOf (p : ZMod 3) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (Fin 3 → ZMod p))
    (mρ : G →* ((Fin 3 → (ZMod p)ˣ) ⋊[coordinatePermutationAction (Fin 3) (ZMod p)ˣ]
      Equiv.Perm (Fin 3)))
    (he : ∀ g v k, e (quotientModuleAction ρ L hL g v) k =
      ((mρ g).left k : ZMod p) * e v ((mρ g).right.symm k))
    (hJ : ¬ J ≤ (SemidirectProduct.rightHom.comp mρ).ker) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      (p + 1) * (p ^ 2 + 1 + (p + 1) * p) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  have hd : Module.finrank F Q = 3 := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  by_cases hirr : ∀ D : Submodule F Q, (∀ g ∈ J, ∀ v ∈ D, β g v ∈ D) → D = ⊥ ∨ D = ⊤
  · have hQ : Nat.card Q = p ^ 3 := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hd, ZMod.card]
    have hfixed : Nat.card (linear_fixed_submodule Y β) ≤ p ^ 3 :=
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hQ
    refine (split_projection_fiber_bound_of_irreducible_quotient hc Y ρ L hL hi J hirr).trans
      ((Nat.add_le_add_right hfixed 1).trans ?_)
    calc
      _ ≤ 2 * p ^ 3 + 3 * p ^ 2 + 2 * p + 1 := by omega
      _ = _ := by ring
  push Not at hirr
  obtain ⟨D, hD, hD₀, hD₁⟩ := hirr
  obtain ⟨d, χ₁, χ₂, χ₃, he'⟩ := exists_three_scalar_characters_of_reducible_odd_action
    (hG.to_subgroup J) hc hd hm (by decide : 3 ≠ 2) (β.comp J.subtype) D hD₀ hD₁
    (fun g => hD g.val g.property)
  have hj : ∃ j ∈ J, (mρ j).right ≠ 1 := by
    by_contra hn
    push Not at hn
    exact hJ (fun j hj => MonoidHom.mem_ker.mpr (hn j hj))
  obtain ⟨j, hjJ, hπ⟩ := hj
  let j' : J := ⟨j, hjJ⟩
  have hsmall := finrank_eigenspace_le_one_of_ternary_monomial_cycle hG β j (χ₃ j' : F) e mρ he hπ
  obtain ⟨h₁, h₂⟩ := separated_line_of_small_eigenspaces (β j) d (he' j') hsmall
  exact split_projection_fiber_le_of_separated_diagonal_line hc Y ρ L hL hi J d j' h₁ h₂ (he' j')

/-- A ternary diagonal kernel of index three confines the heavier weights
when it contains the bottom and the projected index is at least nine. -/
theorem split_prime_power_total_comparison_three_of_ternary_diagonal_kernel
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p b : ℕ} [Fact p.Prime] (hp : 3 ≤ p) [Module (ZMod p) V]
    (hG : IsPGroup 3 G) (hc : p.Coprime 3) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 3 ^ (b + 1))
    (hb : 1 ≤ b) (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod 3) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (Fin 3 → ZMod p))
    (mρ : G →* ((Fin 3 → (ZMod p)ˣ) ⋊[coordinatePermutationAction (Fin 3) (ZMod p)ˣ]
      Equiv.Perm (Fin 3)))
    (he : ∀ g v k, e (quotientModuleAction ρ L hL g v) k =
      ((mρ g).left k : ZMod p) * e v ((mρ g).right.symm k))
    (hYS : Y ≤ (SemidirectProduct.rightHom.comp mρ).ker)
    (hS : (SemidirectProduct.rightHom.comp mρ).ker.index = 3) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := ZMod p
  let F₃ := ZMod 3
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let Z := {U : Subgroup E // B ≤ U}
  let S := (SemidirectProduct.rightHom.comp mρ).ker
  let I := {J : Subgroup G // Y ≤ J}
  let I₀ := {J : I // J.val ≤ S}
  let C := Nat.card (Submodule F Q)
  let R := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
  let N := (p + 1) * (p ^ 2 + 1 + (p + 1) * p)
  let W := Fin b → F₃
  let W₁ := W × F₃
  let T := Multiplicative W₁
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  have hnR : 2 * N ≤ R := twice_plane_line_codimension_capacity_le_scalar_three hp
  have hfull (J : Subgroup G) :
      Nat.card {U : Z // U.val.map SemidirectProduct.rightHom = J} ≤ max C R := by
    let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    have hh := split_projection_fiber_bounds_by_fixed_rank_in_three
      hG hc Y ρ L (fun g _ => hL g) hi hd hm J
    have hh := hh.1
    rwa [if_pos (show J ≤ linearSubspaceStabilizer ρ L from fun g _ => ⟨hL g, hL g⁻¹⟩)] at hh
  by_cases hCR : C < R
  swap
  · have hh (J : Subgroup G) := (hfull J).trans_eq (max_eq_left (le_of_not_gt hCR))
    exact ⟨Multiplicative Q × Multiplicative (Fin (b + 1) → F₃), inferInstance,
      split_prime_power_total_comparison_of_projection_bounds Y ρ L (fun g _ => hL g) hi hh⟩
  have hsource : Nat.card Z ≤ N * Nat.card I + (R - N) * Nat.card I₀ := by
    apply split_interval_card_le_of_marked_projection_bounds Y ρ L (fun g _ => hL g) (fun J => J ≤ S)
    intro J
    dsimp only
    by_cases hJ : J ≤ S
    · exact (hfull J).trans_eq (by rw [max_eq_right hCR.le, if_pos hJ]; omega)
    · rw [if_neg hJ, add_zero]
      exact split_projection_fiber_le_of_nondiagonal_ternary_projection hG hc Y ρ L hL hi J hm e mρ he hJ
  have hSub (X : Type) [AddCommGroup X] [Module F₃ X] :
      Nat.card (Subgroup (Multiplicative X)) = Nat.card (Submodule F₃ X) :=
    Nat.card_congr (AddSubgroup.toSubgroup.toEquiv.symm.trans (AddSubgroup.toZModSubmodule 3).toEquiv)
  have hW : Module.finrank F₃ W = b := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hW₁ : Module.finrank F₃ W₁ = b + 1 := by rw [Module.finrank_prod, hW, Module.finrank_self]
  have hI : Nat.card I ≤ Nat.card (Submodule F₃ W₁) := by
    obtain ⟨z, _⟩ := prime_power_interval_rank_embedding Y hi
    let f : (Fin (b + 1) → F₃) ≃ₗ[F₃] W₁ := LinearEquiv.ofFinrankEq _ _
      (by rw [hW₁, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    exact (Finite.card_le_of_embedding z).trans_eq
      ((Nat.card_congr f.toAddEquiv.toMultiplicative.mapSubgroup.toEquiv).trans (hSub W₁))
  have hs : Y.relIndex S = 3 ^ b := by
    have hh := Subgroup.relIndex_mul_index hYS
    rw [hi, pow_succ, hS] at hh
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) hh
  have hI₀ : Nat.card I₀ ≤ Nat.card (Submodule F₃ W) :=
    (card_projection_interval_inside_le_elementary Y S hs le_rfl).trans_eq (hSub W)
  have hM : 3 * Nat.card (Submodule F₃ W) ≤ Nat.card (Submodule F₃ W₁) := by
    let : Nontrivial W := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank F₃ W by rw [hW]; omega)
    let j (b : Bool) : Submodule F₃ W := if b then ⊤ else ⊥
    have hj : Function.Injective j := by
      intro x y h
      cases x <;> cases y <;> first | rfl | exact False.elim (bot_ne_top h) | exact False.elim (top_ne_bot h)
    have htwo := Nat.card_le_card_of_injective j hj
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at htwo
    have hg := card_submodule_prod_prime_field_growth (p := 3) (V := W)
    change 4 * Nat.card (Submodule F₃ W) + 1 ≤ Nat.card (Submodule F₃ W₁) + 3 at hg
    omega
  have hbound := (hsource.trans (Nat.add_le_add (Nat.mul_le_mul_left N hI) (Nat.mul_le_mul_left _ hI₀))).trans
    (three_space_weight_comparison_of_count_gap hnR hCR.le le_rfl hM)
  -- The marked model uses the final coordinate of the elementary binary projection.
  have hdiv : 3 ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := 3) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  let pr : T →* Multiplicative F₃ :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let χ := ψ.comp pr
  let α := (extensionFieldUnitAction F F Q).comp χ
  let D := Multiplicative Q ⋊[linearActionMulAut α] T
  have hT : Nat.card T = 3 ^ (b + 1) := by
    change Nat.card W₁ = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F₃), hW₁, ZMod.card]
  have hinactive := (card_inactive_last_coordinate_projections_le (A := W) ψ hψ).trans_eq (hSub W)
  have hsum : Nat.card {J : Subgroup T // χ.comp J.subtype = 1} +
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} = Nat.card (Subgroup T) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun J : Subgroup T => χ.comp J.subtype = 1))
  have hmark : Nat.card (Submodule F₃ W₁) - Nat.card (Submodule F₃ W) ≤
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} := by
    rw [hSub W₁] at hsum
    change Nat.card {J : Subgroup T // χ.comp J.subtype = 1} ≤ Nat.card (Submodule F₃ W) at hinactive
    omega
  have hmodel := scalar_three_space_model_card_ge_of_active_projection_count hc hT hd χ hCR.le
  dsimp only at hmodel
  have hh := hbound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (R - C) hmark) _)
  rw [← hSub W₁] at hh
  refine ⟨D, inferInstance, ?_, hh.trans hmodel⟩
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hT,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, hi, htop, finrank_top]
  exact congrArg (· * 3 ^ (b + 1)) hQ

/-- An irreducible odd order-one three-space with active bottom admits the
comparison by confining reducible projections to a proper stabilizer. -/
theorem split_prime_power_total_comparison_three_of_irreducible_active_bottom_odd {G V : Type u}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod q) = 1) (hq₂ : q ≠ 2)
    (hirr : ∀ U : Submodule (ZMod p) (V ⧸ L),
      (∀ g, ∀ v ∈ U, quotientModuleAction ρ L hL g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let S := linearSubspaceStabilizer β A
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  by_cases hA : A = ⊥
  · exact ⟨Multiplicative Q × Multiplicative (Fin a → ZMod q), inferInstance,
      split_prime_power_total_comparison_of_invariant_fixed_eq_bot hG hc Y ρ L hL hi hA⟩
  have hA' : A ≠ ⊤ := by
    intro ht
    apply hY
    ext g v
    exact (show v ∈ A from ht.symm ▸ Submodule.mem_top) g.val g.property
  have hS : S ≠ ⊤ := by
    intro h
    exact (hirr A (fun g => (show g ∈ S from h.symm ▸ Subgroup.mem_top g).1)).elim hA hA'
  have hYS : Y ≤ S := by
    intro y hy
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · change β y v ∈ A
      rwa [show β y v = v from hv y hy]
    · change β y⁻¹ v ∈ A
      rwa [show β y⁻¹ v = v from hv y⁻¹ (Y.inv_mem hy)]
  have hred (J : Subgroup G) (hYJ : Y ≤ J) (U : Submodule F Q) (hU₀ : U ≠ ⊥) (hU₁ : U ≠ ⊤)
      (hU : ∀ g ∈ J, ∀ v ∈ U, β g v ∈ U) : J ≤ S := by
    let τ := β.comp J.subtype
    obtain ⟨e, χ₁, χ₂, χ₃, he⟩ := exists_three_scalar_characters_of_reducible_odd_action
      (hG.to_subgroup J) hc hd hm hq₂ τ U hU₀ hU₁ (fun g => hU g.val g.property)
    have hfix (g : J) (v) (hv : v ∈ linear_fixed_submodule (Y.subgroupOf J) τ) :
        τ g v ∈ linear_fixed_submodule (Y.subgroupOf J) τ := by
      intro y hy
      have hh : τ y (τ g v) = τ g (τ y v) := by
        apply e.injective
        simp only [he]
        exact Prod.ext (Prod.ext (mul_left_comm _ _ _) (mul_left_comm _ _ _)) (mul_left_comm _ _ _)
      rw [hh, hv y hy]
    have he : linear_fixed_submodule (Y.subgroupOf J) τ = A := by
      ext v
      exact ⟨fun h y hy => h ⟨y, hYJ hy⟩ hy, fun h y hy => h y.val hy⟩
    rw [he] at hfix
    exact fun g hg => ⟨hfix ⟨g, hg⟩, hfix ⟨g⁻¹, J.inv_mem hg⟩⟩
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  have hdim : Module.finrank F A ≤ 2 := by
    have hh := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hA')
    rw [finrank_top, hd] at hh
    change Module.finrank F A < 3 at hh
    omega
  let : Fintype A := Fintype.ofFinite _
  have hcard : Nat.card A ≤ p ^ 2 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hdim
  refine split_prime_power_total_comparison_of_scalar_three_space_and_proper_subgroup
    hc Y ρ L (fun g _ => hL g) hi hd ψ hψ S hYS hS ?_
  intro J
  dsimp only
  by_cases hJ : J ≤ S
  · rw [if_pos hJ]
    let : Fintype (⊤ : Subgroup J) := Fintype.ofFinite _
    have hb := split_projection_fiber_bound_of_one_dimensional_blocks_in_three hG hc Y ρ L
      (fun g _ => hL g) hi hd hm J
    dsimp only at hb
    rwa [if_pos (show J ≤ linearSubspaceStabilizer ρ L from fun g _ => ⟨hL g, hL g⁻¹⟩)] at hb
  · rw [if_neg hJ]
    by_cases hYJ : Y ≤ J
    · have hI : ∀ U : Submodule F Q, (∀ g ∈ J, ∀ v ∈ U, β g v ∈ U) → U = ⊥ ∨ U = ⊤ := by
        intro U hU
        by_contra! h
        exact hJ (hred J hYJ U h.1 h.2 hU)
      have hh := split_projection_fiber_bound_of_irreducible_quotient hc Y ρ L hL hi J hI
      refine hh.trans ((Nat.add_le_add_right hcard 1).trans ?_)
      exact (show p ^ 2 + 1 ≤ 2 * (p ^ 2 + p + 1) + 2 by omega).trans
        (twice_projective_plane_add_two_le_card_submodules_finrank_three hd)
    · have hEmpty : IsEmpty {K : {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) //
            splitCoordinateSubgroup Y ρ L (fun g _ => hL g) ≤ K} //
          K.val.map SemidirectProduct.rightHom = J} :=
        ⟨fun K => hYJ (K.property ▸ (splitIntervalCoordinates Y ρ L (fun g _ => hL g) K.val).property.1)⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _

/-- For invariant bottom in relative dimension three at projected prime
three, all order-one intervals admit an exact-index comparison. -/
theorem split_prime_power_total_comparison_three_of_invariant_ternary
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 3 G) (hc : p.Coprime 3) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 3 ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 3) (hm : orderOf (p : ZMod 3) = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  by_cases hirr : ∀ D : Submodule F Q, (∀ g v, v ∈ D → β g v ∈ D) → D = ⊥ ∨ D = ⊤
  swap
  · push Not at hirr
    obtain ⟨U, hU, hU₀, hU₁⟩ := hirr
    obtain ⟨e, χ₁, χ₂, χ₃, he⟩ :=
      exists_three_scalar_characters_of_reducible_odd_action hG hc hd hm (by decide : 3 ≠ 2) β U hU₀ hU₁ hU
    let t : ((F × F) × F) ≃ₗ[F] (Fin 3 → F) :=
      { toFun := fun v => ![v.1.1, v.1.2, v.2]
        invFun := fun f => ((f 0, f 1), f 2)
        left_inv := fun _ => rfl
        right_inv := by intro f; funext i; fin_cases i <;> rfl
        map_add' := by intro v w; funext i; fin_cases i <;> rfl
        map_smul' := by intro c v; funext i; fin_cases i <;> rfl }
    let χ : Fin 3 → G →* Fˣ := ![χ₁, χ₂, χ₃]
    refine split_prime_power_total_comparison_three_of_invariant_diagonal hG hc Y ρ L hL hi hd hm
      (e.trans t) χ (fun g v i => ?_)
    fin_cases i
    · exact congrArg (fun x : (F × F) × F => x.1.1) (he g v)
    · exact congrArg (fun x : (F × F) × F => x.1.2) (he g v)
    · exact congrArg (fun x : (F × F) × F => x.2) (he g v)
  by_cases hY : β.comp Y.subtype = 1
  swap
  · exact split_prime_power_total_comparison_three_of_irreducible_active_bottom_odd hG hc Y ρ L hL hi hd hm
      (by decide : 3 ≠ 2) hirr hY
  have hYker : Y ≤ β.ker := fun y hy =>
    MonoidHom.mem_ker.mpr (DFunLike.congr_fun hY (⟨y, hy⟩ : Y))
  by_cases ha : a ≤ 1
  · have hdiv := Subgroup.index_dvd_of_le hYker
    rw [Subgroup.index_ker β, hi] at hdiv
    have hc₃ : Nat.card β.range ∣ 3 := hdiv.trans (by simpa only [pow_one] using Nat.pow_dvd_pow 3 ha)
    let : IsCyclic β.range := isCyclic_of_card_dvd_prime (p := 3) hc₃
    exact split_prime_power_total_comparison_three_of_irreducible_cyclic_image hG hc Y ρ L hL hi hd hm hirr
  rcases split_prime_power_total_comparison_three_ternary_or_nondiagonal hG hc Y ρ L hL hi hd hm with
    h | ⟨e, mρ, he, hS⟩
  · exact h
  · have hYS : Y ≤ (SemidirectProduct.rightHom.comp mρ).ker := by
      intro g hg
      have h : β g = 1 := MonoidHom.mem_ker.mp (hYker hg)
      have hh : monomialLinearAction (Fin 3) F (mρ g) = monomialLinearAction (Fin 3) F 1 := by
        apply LinearEquiv.ext
        intro v
        obtain ⟨w, rfl⟩ := e.surjective v
        funext k
        have h' := (he g w k).symm
        rw [show quotientModuleAction ρ L hL g = 1 from h] at h'
        change ((mρ g).left k : F) * e w ((mρ g).right.symm k) = e w k at h'
        rw [map_one]
        exact h'
      exact MonoidHom.mem_ker.mpr (congrArg SemidirectProduct.right
        (monomialLinearAction_injective (Fin 3) F hh))
    have hp : 3 ≤ p := by
      have hp₂ := (Fact.out : p.Prime).two_le
      by_contra! h
      have he : p = 2 := by omega
      subst p
      have h : orderOf (2 : ZMod 3) ≠ 1 := fun hh =>
        (by decide : (2 : ZMod 3) ≠ 1) (orderOf_eq_one_iff.mp hh)
      exact h hm
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    exact split_prime_power_total_comparison_three_of_ternary_diagonal_kernel hp hG hc Y ρ L hL hi
      (by omega) hd hm e mρ he hYS hS

/-- At projected prime three, the relative three-dimensional
order-one comparison holds through Sylow restriction. -/
theorem coprime_prime_power_total_comparison_three_of_one_dimensional_blocks_ternary
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = 3 ^ a) (hc : p.Coprime 3)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 3)
    (hm : orderOf (p : ZMod 3) = 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = 3 ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  by_cases hst : linearSubspaceStabilizer ρ L = ⊤
  swap
  · exact coprime_prime_power_total_comparison_three_of_one_dimensional_blocks_of_proper_stabilizer
      S B hi hc hd hm P hst
  have hLg (g : P) : ∀ v ∈ L, ρ g v ∈ L :=
    (show g ∈ linearSubspaceStabilizer ρ L from hst.symm ▸ Subgroup.mem_top g).1
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_three_of_invariant_ternary
      P.isPGroup' hc Y ρ L hLg hy hd hm
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- For every coprime prime-power projected interval, the exact-index
total comparison holds below four times the first active dimension. -/
theorem coprime_prime_power_total_comparison_below_fourth_active_dimension_all
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) < 4 * orderOf (p : ZMod q)) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  by_cases hm : 2 ≤ orderOf (p : ZMod q)
  · exact coprime_prime_power_total_comparison_below_fourth_active_dimension_of_large_blocks S B hi hc hd hm
  have hp0 : (p : ZMod q) ≠ 0 := fun h =>
    ((Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm) ((ZMod.natCast_eq_zero_iff p q).mp h)
  have hpos : 0 < orderOf (p : ZMod q) := (isUnit_iff_ne_zero.mpr hp0).isOfFinOrder.orderOf_pos
  have h₁ : orderOf (p : ZMod q) = 1 := by omega
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  change Module.finrank (ZMod p) (V ⧸ L) < _ at hd
  by_cases hlt : Module.finrank (ZMod p) (V ⧸ L) < 3 * orderOf (p : ZMod q)
  · exact coprime_prime_power_total_comparison_below_third_active_dimension_all S B hi hc hlt
  have hdim : Module.finrank (ZMod p) (V ⧸ L) = 3 := by omega
  by_cases hq₂ : q = 2
  · subst q
    exact coprime_prime_power_total_comparison_three_of_one_dimensional_blocks_binary S B hi hc hdim h₁
  by_cases hq₃ : q = 3
  · subst q
    exact coprime_prime_power_total_comparison_three_of_one_dimensional_blocks_ternary S B hi hc hdim h₁
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  exact coprime_prime_power_total_comparison_three_of_one_dimensional_blocks_of_projected_prime_gt_three
    S B hi hc hdim h₁ (by omega)

/-- For an active scalar projection, the fiber counts every coefficient
subspace with weight equal to the cardinality of its quotient. -/
theorem scalar_active_projection_coordinate_sum_eq_codimension_weights {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (χ : G →* (ZMod p)ˣ) (J : Subgroup G) (hJ : χ.comp J.subtype ≠ 1)
    [Fintype (Submodule (ZMod p) V)]
    [Fintype {z : SplitIntervalCoordinates ⊥ ((extensionFieldUnitAction (ZMod p) (ZMod p) V).comp χ) ⊥ //
      z.val.1 = J}] :
    (∑ z : {z : SplitIntervalCoordinates ⊥ ((extensionFieldUnitAction (ZMod p) (ZMod p) V).comp χ) ⊥ //
      z.val.1 = J},
      splitCoordinateMultiplicity ⊥ ((extensionFieldUnitAction (ZMod p) (ZMod p) V).comp χ) ⊥ z.val) =
      ∑ D : Submodule (ZMod p) V, p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) D) := by
  classical
  let F := ZMod p
  let ρ := (extensionFieldUnitAction F F V).comp χ
  let T := {z : SplitIntervalCoordinates ⊥ ρ ⊥ // z.val.1 = J}
  let f (D : Submodule F V) : T := ⟨scalarModelCoordinate (p := p) χ J D, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro D U hh
      exact Submodule.restrictScalars_injective F F V (congrArg (fun z : T => z.val.val.2) hh)
    · intro z
      refine ⟨z.val.val.2, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext z.property.symm
      change z.val.val.2.restrictScalars F = z.val.val.2
      exact Submodule.restrictScalars_self _
  let e := Equiv.ofBijective f hf
  let w (z : T) := splitCoordinateMultiplicity ⊥ ρ ⊥ z.val
  change (∑ z : T, w z) = ∑ D : Submodule F V, _
  rw [← Equiv.sum_comp e w]
  apply Finset.sum_congr rfl
  intro D _
  change splitCoordinateMultiplicity ⊥ ρ ⊥ (scalarModelCoordinate χ J D) = _
  rw [scalarModelCoordinate_multiplicity_of_active χ J D hJ, Submodule.restrictScalars_self]
  let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
  let : Fintype (V ⧸ D) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
  congr 1
  have h := D.finrank_quotient_add_finrank
  change Module.finrank F (V ⧸ D) + Module.finrank F D = Module.finrank F V at h
  change Module.finrank F (V ⧸ D) = Module.finrank F V - Module.finrank F D
  omega

/-- A scalar model realizes the marked codimension weight in every dimension. -/
theorem scalar_model_card_ge_of_codimension_weights {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (hi : Nat.card G = q ^ a) (χ : G →* (ZMod p)ˣ)
    [Fintype (Submodule (ZMod p) V)] :
    let F := ZMod p
    let C := Nat.card (Submodule F V)
    let R := ∑ D : Submodule F V, p ^ (Module.finrank F V - Module.finrank F D)
    let ρ := (extensionFieldUnitAction F F V).comp χ
    C * Nat.card (Subgroup G) + (R - C) * Nat.card {J : Subgroup G // χ.comp J.subtype ≠ 1} ≤
      Nat.card (Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G)) := by
  classical
  have hsize : Nat.card (Submodule (ZMod p) V) ≤
      ∑ D : Submodule (ZMod p) V, p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) D) := by
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _ : Submodule (ZMod p) V, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  refine split_model_card_ge_of_marked_projection_bounds hc hi _ (fun J => χ.comp J.subtype ≠ 1)
    hsize ?_ (fun J h _ => (scalar_active_projection_coordinate_sum_eq_codimension_weights χ J h).ge)
  intro J h
  have hχ := not_not.mp h
  apply MonoidHom.ext
  intro g
  change extensionFieldUnitAction (ZMod p) (ZMod p) V (χ g.val) = 1
  have hg : χ g.val = 1 := DFunLike.congr_fun hχ g
  rw [hg, map_one]

/-- Embed each coordinate in the coefficient quotient with its codimension weight. -/
theorem exists_weighted_coefficient_coordinate_embedding {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (J : Subgroup G) :
    let F := ZMod p
    let Q := V ⧸ L
    let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
    ∃ f : T → Submodule F Q, Function.Injective f ∧
      ∀ z, f z = z.val.val.2.map L.mkQ ∧
        splitCoordinateMultiplicity Y ρ L z.val ≤
          p ^ (Module.finrank F Q - Module.finrank F (f z)) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let f (z : T) : Submodule F Q := z.val.val.2.map L.mkQ
  let w (D : Submodule F Q) := p ^ (Module.finrank F Q - Module.finrank F D)
  have hf : Function.Injective f := by
    intro x y he
    have hh := L.comapMkQRelIso.symm.injective
      (a₁ := ⟨x.val.val.2, x.val.property.2.1⟩)
      (a₂ := ⟨y.val.val.2, y.val.property.2.1⟩) he
    have hD := congrArg Subtype.val hh
    exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm) hD))
  have hb (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ w (f z) := by
    let D := z.val.val.2
    let τ := quotientModuleAction (ρ.comp z.val.val.1.subtype) D
      (fun j => z.val.property.2.2 j.val j.property)
    let A := linear_fixed_submodule (Y.subgroupOf z.val.val.1) τ
    let U := (linear_fixed_submodule ⊤ τ).comap A.subtype
    let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
    let : Finite (Q ⧸ f z) := Finite.of_surjective (f z).mkQ (f z).mkQ_surjective
    let : Fintype (Q ⧸ f z) := Fintype.ofFinite _
    change Nat.card (A ⧸ U) ≤ _
    refine ((Nat.card_le_card_of_surjective U.mkQ U.mkQ_surjective).trans
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)).trans ?_
    have he := Submodule.quotientQuotientEquivQuotient L D z.val.property.2.1
    rw [← Nat.card_congr he.toEquiv, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F), ZMod.card]
    have hd := (f z).finrank_quotient_add_finrank
    change Module.finrank F (Q ⧸ f z) + Module.finrank F (f z) = Module.finrank F Q at hd
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by change Module.finrank F (Q ⧸ f z) ≤ Module.finrank F Q - Module.finrank F (f z); omega)
  exact ⟨f, hf, fun z => ⟨rfl, hb z⟩⟩

/-- All projections are bounded by the full scalar codimension weights on the coefficient quotient. -/
theorem split_projection_fiber_le_of_full_codimension_weights {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    [Fintype (Submodule (ZMod p) (V ⧸ L))] (J : Subgroup G) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      ∑ D : Submodule (ZMod p) (V ⧸ L), p ^ (Module.finrank (ZMod p) (V ⧸ L) - Module.finrank (ZMod p) D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype T := Fintype.ofFinite _
  obtain ⟨f, hf, hb⟩ := exists_weighted_coefficient_coordinate_embedding Y ρ L J
  let w (D : Submodule F Q) := p ^ (Module.finrank F Q - Module.finrank F D)
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
  calc
    _ ≤ ∑ z : T, w (f z) := Finset.sum_le_sum (fun z _ => (hb z).2)
    _ = ∑ D ∈ Finset.univ.image f, w D := (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ D, w D := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- A proper subgroup can confine the heavier scalar codimension weights in any dimension. -/
theorem split_prime_power_total_comparison_of_codimension_weights_and_proper_subgroup
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (ψ : Multiplicative (ZMod q) →* (ZMod p)ˣ) (hψ : Function.Injective ψ)
    (S : Subgroup G) (hYS : Y ≤ S) (hst : S ≠ ⊤)
    (hb : ∀ J : Subgroup G, ¬ J ≤ S →
      let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        Nat.card (Submodule (ZMod p) (V ⧸ L))) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let Q := V ⧸ L
  let C := Nat.card (Submodule F Q)
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  let n₀ := ∑ D : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F D)
  have hsize : C ≤ n₀ := by
    change Nat.card (Submodule F Q) ≤ _
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _ : Submodule F Q, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  have ha : a ≠ 0 := by
    intro he
    have ht : Y = ⊤ := Subgroup.index_eq_one.mp (by simpa only [he, pow_zero] using hi)
    exact hst (top_unique (ht ▸ hYS))
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  have hbound (J : Subgroup G) :
      Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
        (if J ≤ S then n₀ else C) := by
    by_cases hJ : J ≤ S
    · rw [if_pos hJ]
      exact split_projection_fiber_le_of_full_codimension_weights hc Y ρ L hL hi J
    · rw [if_neg hJ]
      exact hb J hJ
  have hsource :=
    split_interval_card_le_of_proper_subgroup_projection_bounds Y ρ L hL hi hsize S hYS hst hbound
  let T := Multiplicative ((Fin b → ZMod q) × ZMod q)
  let pr : T →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
        map_one' := rfl, map_mul' := fun _ _ => rfl }
  let χ := ψ.comp pr
  let α := (extensionFieldUnitAction F F Q).comp χ
  let D := Multiplicative Q ⋊[linearActionMulAut α] T
  have hT : Nat.card T = q ^ (b + 1) := by
    change Nat.card ((Fin b → ZMod q) × ZMod q) = _
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card, pow_succ]
  have hTe : Nat.card (Subgroup (Multiplicative (Fin (b + 1) → ZMod q))) = Nat.card (Subgroup T) := by
    let Fq := ZMod q
    have he : Module.finrank Fq (Fin (b + 1) → Fq) = Module.finrank Fq ((Fin b → Fq) × Fq) := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
    let e := (LinearEquiv.ofFinrankEq _ _ he).toAddEquiv.toMultiplicative
    exact Nat.card_congr (e.mapSubgroup).toEquiv
  have hn := card_unmarked_subgroups_le_card_active_projections (b := b) ψ hψ
  dsimp only at hsource hn
  rw [hTe] at hsource
  have hcount := (hsource.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _)).trans
    (scalar_model_card_ge_of_codimension_weights hc hT χ)
  refine ⟨D, inferInstance, ?_, hcount⟩
  let : Fintype Q := Fintype.ofFinite _
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hT,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, hi, htop, finrank_top]
  exact congrArg (· * q ^ (b + 1)) hQ

/-- For order one and relative dimension four, a proper bottom
stabilizer supplies the scalar model comparison. -/
theorem split_prime_power_total_comparison_four_of_one_dimensional_blocks_of_proper_stabilizer
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod q) = 1)
    (hst : linearSubspaceStabilizer ρ L ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  have hp : 3 ≤ p := by
    have hdiv' : q ∣ p - 1 := by simpa [Nat.card_eq_fintype_card, ZMod.card] using hdiv
    have hq := (Fact.out : q.Prime).two_le
    have hle := Nat.le_of_dvd (by have := (Fact.out : p.Prime).one_lt; omega) hdiv'
    omega
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  exact split_prime_power_total_comparison_of_codimension_weights_and_proper_subgroup
    hc Y ρ L hL hi ψ hψ (linearSubspaceStabilizer ρ L)
    (fun y hy => ⟨hL y hy, hL y⁻¹ (Y.inv_mem hy)⟩) hst
    (split_projection_fiber_le_of_nonstabilizing_projection_in_four hp hG hc Y ρ L hL hi hd hm)

/-- The proper-stabilizer dimension-four comparison lifts through a
Sylow restriction with the indicated stabilizer. -/
theorem coprime_prime_power_total_comparison_four_of_one_dimensional_blocks_of_proper_stabilizer
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hm : orderOf (p : ZMod q) = 1) (P : Sylow q G)
    (hst :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      linearSubspaceStabilizer ρ L ≠ ⊤) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_four_of_one_dimensional_blocks_of_proper_stabilizer
      P.isPGroup' hc Y ρ L hL hy hd hm hst
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- Embed the projection coordinates into the two bottom-averaging components. -/
theorem exists_weighted_bottom_fixed_coordinate_embedding
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (J : Subgroup G) :
    let F := ZMod p
    let β := quotientModuleAction ρ L hL
    let A := linear_fixed_submodule Y β
    let W := (subgroup_average Y β).ker
    let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
    ∃ f : T → Submodule F W × Submodule F A, Function.Injective f ∧
      ∀ z, f z = ((z.val.val.2.map L.mkQ).comap W.subtype,
        (z.val.val.2.map L.mkQ).comap A.subtype) ∧
        splitCoordinateMultiplicity Y ρ L z.val ≤
          p ^ (Module.finrank F A - Module.finrank F (f z).2) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let W := (subgroup_average Y β).ker
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc Y
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let X (z : T) : Submodule F Q := z.val.val.2.map L.mkQ
  have hX (z : T) : ∀ g ∈ Y, ∀ v ∈ X z, β g v ∈ X z := by
    intro g hg v hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_map.mpr ⟨ρ g u, z.val.property.2.2 g (z.val.property.1 hg) u hu, rfl⟩
  let f (z : T) : Submodule F W × Submodule F A := ((X z).comap W.subtype, (X z).comap A.subtype)
  have hs (z : T) : X z = (X z ⊓ A) ⊔ (X z ⊓ W) := by
    have hh := (invariant_submodule_eq_fixed_sup_moving Y β hr (X z) (hX z)).1
    rwa [subgroup_average_range Y β hr] at hh
  have hf : Function.Injective f := by
    intro x y he
    have h₁ := congrArg (fun z : Submodule F W × Submodule F A => z.1.map W.subtype) he
    change ((X x).comap W.subtype).map W.subtype = ((X y).comap W.subtype).map W.subtype at h₁
    rw [Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype] at h₁
    have h₂ := congrArg (fun z : Submodule F W × Submodule F A => z.2.map A.subtype) he
    change ((X x).comap A.subtype).map A.subtype = ((X y).comap A.subtype).map A.subtype at h₂
    rw [Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype] at h₂
    have hfix' : X x ⊓ A = X y ⊓ A := by simpa only [inf_comm] using h₂
    have hmove : X x ⊓ W = X y ⊓ W := by simpa only [inf_comm] using h₁
    have hxy := (hs x).trans ((congrArg₂ (· ⊔ ·) hfix' hmove).trans (hs y).symm)
    have hh := L.comapMkQRelIso.symm.injective
      (a₁ := ⟨x.val.val.2, x.val.property.2.1⟩)
      (a₂ := ⟨y.val.val.2, y.val.property.2.1⟩) hxy
    exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm) (congrArg Subtype.val hh)))
  let weight (U : Submodule F A) := p ^ (Module.finrank F A - Module.finrank F U)
  have hweight (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ weight (f z).2 := by
    let J' := z.val.val.1
    let D := z.val.val.2
    let : Finite (V ⧸ D) := Finite.of_surjective D.mkQ D.mkQ_surjective
    let τ := quotientModuleAction (ρ.comp J'.subtype) D
      (fun j => z.val.property.2.2 j.val j.property)
    let A' := linear_fixed_submodule (Y.subgroupOf J') τ
    let B' := linear_fixed_submodule ⊤ τ
    let t := L.mapQ D LinearMap.id z.val.property.2.1
    have he (j : J') (u : Q) : t (β j.val u) = τ j (t u) := by
      obtain ⟨w, rfl⟩ := L.mkQ_surjective u
      rfl
    let g : A →ₗ[F] A' := (t.comp A.subtype).codRestrict A' fun v j hj => by
      change τ j (t v.val) = t v.val
      rw [← he, v.property j.val hj]
    have hg : Function.Surjective g := by
      intro x
      obtain ⟨v, hv⟩ := D.mkQ_surjective x.val
      have ht : t (L.mkQ v) = x.val := hv
      have hh (y : Y) : β y.val (L.mkQ v) - L.mkQ v ∈ t.ker := by
        change t _ = 0
        rw [map_sub, he ⟨y.val, z.val.property.1 y.property⟩, ht, x.property _ y.property, sub_self]
      obtain ⟨w, hw, hwv⟩ := exists_fixed_representative_of_fixed_quotient Y β hr t.ker (L.mkQ v) hh
      refine ⟨⟨w, fun y hy => hw ⟨y, hy⟩⟩, Subtype.ext ?_⟩
      change t w = x.val
      change t (w - L.mkQ v) = 0 at hwv
      rw [map_sub, ht] at hwv
      exact sub_eq_zero.mp hwv
    change Nat.card (A' ⧸ B'.comap A'.subtype) ≤ weight (f z).2
    apply (Nat.card_le_card_of_surjective _ (B'.comap A'.subtype).mkQ_surjective).trans
    have htker : t.ker = X z := by
      change (L.mapQ D LinearMap.id z.val.property.2.1).ker = D.map L.mkQ
      rw [Submodule.ker_mapQ, Submodule.comap_id]
    have hk : g.ker = (f z).2 := by
      ext v
      change g v = 0 ↔ v.val ∈ X z
      rw [← htker]
      change g v = 0 ↔ t v.val = 0
      exact ⟨congrArg Subtype.val, fun hv => Subtype.ext hv⟩
    rw [← Nat.card_congr (g.quotKerEquivOfSurjective hg).toEquiv, hk]
    let : Finite (A ⧸ (f z).2) := Finite.of_surjective (f z).2.mkQ (f z).2.mkQ_surjective
    let : Fintype (A ⧸ (f z).2) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    have hd := (f z).2.finrank_quotient_add_finrank
    change Module.finrank F (A ⧸ (f z).2) + Module.finrank F (f z).2 = Module.finrank F A at hd
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
  exact ⟨f, hf, fun z => ⟨rfl, hweight z⟩⟩

/-- Count each invariant kernel intersection by its two bottom-averaging
components, weighting only the surviving bottom-fixed quotient. -/
theorem split_projection_fiber_le_of_bottom_fixed_codimension_weights
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G) [Fintype Y]
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a) (J : Subgroup G) :
    let F := ZMod p
    let Q := V ⧸ L
    let β := quotientModuleAction ρ L hL
    let A := linear_fixed_submodule Y β
    let W := (subgroup_average Y β).ker
    let _ : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
    let _ : Fintype (Submodule F A) := Fintype.ofFinite _
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule F W) * ∑ U : Submodule F A, p ^ (Module.finrank F A - Module.finrank F U) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let W := (subgroup_average Y β).ker
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype (Submodule F A) := Fintype.ofFinite _
  let : Fintype (Submodule F W) := Fintype.ofFinite _
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Fintype T := Fintype.ofFinite _
  obtain ⟨f, hf, hweight⟩ := exists_weighted_bottom_fixed_coordinate_embedding hG hc Y ρ L hL J
  let weight (U : Submodule F A) := p ^ (Module.finrank F A - Module.finrank F U)
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
  calc
    _ ≤ ∑ z : T, weight (f z).2 := Finset.sum_le_sum (fun z _ => (hweight z).2)
    _ = ∑ z ∈ Finset.univ.image f, weight z.2 := by rw [Finset.sum_image hf.injOn]
    _ ≤ ∑ z : Submodule F W × Submodule F A, weight z.2 := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = Nat.card (Submodule F W) * ∑ U : Submodule F A, weight U := by
      rw [Fintype.sum_prod_type]
      simp [Nat.card_eq_fintype_card]

/-- The weighted sum of subspaces in a plane has one term of weight
p squared, one of weight one and at most p plus one terms of weight p. -/
theorem sum_codimension_weights_le_of_finrank_two {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    [Fintype (Submodule (ZMod p) V)] (hd : Module.finrank (ZMod p) V = 2) :
    (∑ U : Submodule (ZMod p) V, p ^ (2 - Module.finrank (ZMod p) U)) ≤ 2 * p ^ 2 + p + 1 := by
  classical
  let F := ZMod p
  let I := Submodule F V
  have hp := (Fact.out : p.Prime).two_le
  have hp' : p ≤ p ^ 2 := by nlinarith
  have h (U : I) : p ^ (2 - Module.finrank F U) + (if U = ⊤ then p else 0) ≤
      p + (if U = ⊥ then p ^ 2 - p else 0) + (if U = ⊤ then 1 else 0) := by
    by_cases ht : U = ⊤
    · have hnot : U ≠ ⊥ := by
        intro he
        have hbad := congrArg (fun D : I => Module.finrank F D) (ht.symm.trans he)
        rw [finrank_bot, finrank_top, hd] at hbad
        contradiction
      have h₂ : Module.finrank F U = 2 := by rw [ht, finrank_top, hd]
      rw [if_pos ht, if_neg hnot, if_pos ht, h₂, Nat.sub_self, pow_zero]
      omega
    by_cases hb : U = ⊥
    · rw [if_neg ht, add_zero, if_pos hb, if_neg ht, add_zero, hb, finrank_bot, Nat.sub_zero]
      omega
    · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
      rw [finrank_top, hd] at hlt
      have hpos : 0 < Module.finrank F U :=
        Nat.pos_of_ne_zero (fun hz => hb (Submodule.finrank_eq_zero.mp hz))
      have he : Module.finrank F U = 1 := by omega
      simp [he, ht, hb]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun U _ => h U)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Fintype.sum_ite_eq' (⊤ : I) (fun _ => p),
    Fintype.sum_ite_eq' (⊥ : I) (fun _ => p ^ 2 - p),
    Fintype.sum_ite_eq' (⊤ : I) (fun _ => 1)] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.cast_id] at hs
  have hcnt := Nat.mul_le_mul_right p (card_submodule_le_prime_add_three_of_finrank_le_two hd.le)
  change Nat.card I * p ≤ (p + 3) * p at hcnt
  rw [Nat.add_mul, ← pow_two] at hcnt
  change (∑ U : I, p ^ (2 - Module.finrank F U)) ≤ _
  omega

/-- A two-dimensional bottom-fixed space fits the central comparison
in relative dimension four and characteristic at least three. -/
theorem split_prime_power_total_comparison_four_of_invariant_fixed_rank_two
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hY : Module.finrank (ZMod p) (linear_fixed_submodule Y (quotientModuleAction ρ L hL)) = 2) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Y := Fintype.ofFinite _
  let W := (subgroup_average Y β).ker
  let : Fintype (Submodule F A) := Fintype.ofFinite _
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc Y
  have hs := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel Y β hr)
  change Module.finrank F A + Module.finrank F W = Module.finrank F Q at hs
  change Module.finrank F A = 2 at hY
  change Module.finrank F Q = 4 at hd
  have hW : Module.finrank F W = 2 := by omega
  have hcount := card_submodule_le_prime_add_three_of_finrank_le_two hW.le
  have hweight := sum_codimension_weights_le_of_finrank_two hY
  have hcap : (p + 3) * (2 * p ^ 2 + p + 1) ≤ Nat.card (Submodule F Q) := by
    refine le_trans ?_ (three_line_weight_le_card_submodules_finrank_four hd)
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
    nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 4)]
  apply split_prime_power_total_comparison_of_projection_bounds Y ρ L (fun g _ => hL g) hi
  intro J
  have hb := split_projection_fiber_le_of_bottom_fixed_codimension_weights hG hc Y ρ L hL hi J
  change _ ≤ Nat.card (Submodule F W) *
    ∑ U : Submodule F A, p ^ (Module.finrank F A - Module.finrank F U) at hb
  rw [hY] at hb
  exact hb.trans ((Nat.mul_le_mul hcount hweight).trans hcap)

/-- At most one bottom-fixed dimension suffices for the central comparison
with an invariant coefficient quotient of dimension at least three. -/
theorem split_prime_power_total_comparison_of_invariant_fixed_rank_le_one
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : 3 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (hY : Module.finrank (ZMod p) (linear_fixed_submodule Y (quotientModuleAction ρ L hL)) ≤ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    let D := Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q)
    Nat.card D = B.index ∧ Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Y := Fintype.ofFinite _
  let W := (subgroup_average Y β).ker
  change Module.finrank F A ≤ 1 at hY
  by_cases hA : Module.finrank F A = 0
  · exact split_prime_power_total_comparison_of_invariant_fixed_eq_bot hG hc Y ρ L hL hi
      (Submodule.finrank_eq_zero.mp hA)
  have hA₁ : Module.finrank F A = 1 := by omega
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc Y
  have hc' := isCompl_fixed_averaging_kernel Y β hr
  have hdim := Submodule.finrank_add_eq_of_isCompl hc'
  change Module.finrank F A + Module.finrank F W = Module.finrank F Q at hdim
  change 3 ≤ Module.finrank F Q at hd
  have hW : 2 ≤ Module.finrank F W := by omega
  let eA : A ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (hA₁.trans (Module.finrank_self F).symm)
  let e := ((LinearEquiv.refl F W).prodCongr eA.symm).trans
    ((LinearEquiv.prodComm F W A).trans (A.prodEquivOfIsCompl W hc'))
  have hcentral : Nat.card (Submodule F W) * (p + 1) ≤ Nat.card (Submodule F Q) := by
    have hh := card_submodule_mul_prime_add_one_le_prod_field (V := W) (p := p) hW
    change _ ≤ Nat.card (Submodule F (W × F)) at hh
    exact hh.trans_eq (Nat.card_congr (Submodule.orderIsoMapComap e).toEquiv)
  let : Fintype (Submodule F A) := Fintype.ofFinite _
  have hsum : (∑ U : Submodule F A, p ^ (Module.finrank F A - Module.finrank F U)) = p + 1 := by
    have hu (U : Submodule F A) :
        p ^ (Module.finrank F A - Module.finrank F U) =
          (if U = ⊥ then p else 0) + (if U = ⊤ then 1 else 0) := by
      by_cases hz : U = ⊥
      · have ht : U ≠ ⊤ := by
          intro h
          have he := congrArg (fun D : Submodule F A => Module.finrank F D) (hz.symm.trans h)
          rw [finrank_bot, finrank_top, hA₁] at he
          contradiction
        rw [if_pos hz, if_neg ht, add_zero, hz, finrank_bot, hA₁, Nat.sub_zero, pow_one]
      have hpos : 0 < Module.finrank F U :=
        Nat.pos_of_ne_zero (fun he => hz (Submodule.finrank_eq_zero.mp he))
      have hle : Module.finrank F U ≤ Module.finrank F A := Submodule.finrank_le U
      have ht : U = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      rw [if_neg hz, if_pos ht, zero_add, ht, finrank_top, hA₁, Nat.sub_self, pow_zero]
    rw [Finset.sum_congr rfl (fun U _ => hu U), Finset.sum_add_distrib,
      Fintype.sum_ite_eq' (⊥ : Submodule F A) (fun _ => p),
      Fintype.sum_ite_eq' (⊤ : Submodule F A) (fun _ => 1)]
  apply split_prime_power_total_comparison_of_projection_bounds Y ρ L (fun g _ => hL g) hi
  intro J
  have hb := split_projection_fiber_le_of_bottom_fixed_codimension_weights hG hc Y ρ L hL hi J
  change _ ≤ Nat.card (Submodule F W) *
    ∑ U : Submodule F A, p ^ (Module.finrank F A - Module.finrank F U) at hb
  rw [hsum] at hb
  exact hb.trans hcentral

/-- The direct-product bound lifts through a transitive Sylow restriction. -/
theorem coprime_prime_power_total_comparison_of_invariant_fixed_rank_le_one
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      3 ≤ Module.finrank (ZMod p) (V ⧸ L))
    (P : Sylow q G)
    (hstable :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hY :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
      Module.finrank (ZMod p) (linear_fixed_submodule Y (quotientModuleAction ρ L hstable)) ≤ 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨_, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨hcard, hcount⟩ :=
    split_prime_power_total_comparison_of_invariant_fixed_rank_le_one P.isPGroup' hc Y ρ L hstable hy hd hY
  exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance,
    hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- The direct-product bound lifts through a transitive Sylow restriction. -/
theorem coprime_prime_power_total_comparison_four_of_invariant_fixed_rank_two
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4)
    (P : Sylow q G)
    (hstable :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hY :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
      Module.finrank (ZMod p) (linear_fixed_submodule Y (quotientModuleAction ρ L hstable)) = 2) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨_, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨hcard, hcount⟩ :=
    split_prime_power_total_comparison_four_of_invariant_fixed_rank_two hp P.isPGroup' hc Y ρ L hstable hy hd hY
  exact ⟨Multiplicative (V ⧸ L) × Multiplicative (Fin a → ZMod q), inferInstance,
    hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- A projection containing the bottom preserves either averaging summand
exactly when it preserves the other. -/
theorem projection_preserves_fixed_iff_preserves_moving {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y J : Subgroup G) [Fintype Y]
    (hYJ : Y ≤ J) (ρ : G →* V ≃ₗ[ZMod p] V) :
    let A := linear_fixed_submodule Y ρ
    let W := (subgroup_average Y ρ).ker
    (∀ g ∈ J, ∀ v ∈ A, ρ g v ∈ A) ↔ (∀ g ∈ J, ∀ v ∈ W, ρ g v ∈ W) := by
  let F := ZMod p
  let A := linear_fixed_submodule Y ρ
  let W := (subgroup_average Y ρ).ker
  let σ := ρ.comp J.subtype
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc Y
  have hAW := isCompl_fixed_averaging_kernel Y ρ hr
  have hdim := Submodule.finrank_add_eq_of_isCompl hAW
  change Module.finrank F A + Module.finrank F W = Module.finrank F V at hdim
  have hsplit (C : Submodule F V) (hC : ∀ g, ∀ v ∈ C, σ g v ∈ C) :
      C = (C ⊓ A) ⊔ (C ⊓ W) := by
    have hh := (invariant_submodule_eq_fixed_sup_moving Y ρ hr C
      (fun g hg => hC ⟨g, hYJ hg⟩)).1
    rwa [subgroup_average_range Y ρ hr] at hh
  change (∀ g ∈ J, ∀ v ∈ A, ρ g v ∈ A) ↔ (∀ g ∈ J, ∀ v ∈ W, ρ g v ∈ W)
  constructor
  · intro hA
    obtain ⟨C, hC, hCinv⟩ := exists_invariant_complement_of_coprime_action
      (hG.to_subgroup J) hc σ A (fun g => hA g.val g.property)
    have hdimC := Submodule.finrank_add_eq_of_isCompl hC
    change Module.finrank F A + Module.finrank F C = Module.finrank F V at hdimC
    have hCA : C ⊓ A = ⊥ := hC.disjoint.symm.eq_bot
    have hCW : C ≤ W := by
      conv_lhs => rw [hsplit C hCinv, hCA, bot_sup_eq]
      exact inf_le_right
    have he : C = W := Submodule.eq_of_le_of_finrank_le hCW (show Module.finrank F W ≤ Module.finrank F C by omega)
    exact fun g hg => he ▸ hCinv ⟨g, hg⟩
  · intro hW
    obtain ⟨C, hC, hCinv⟩ := exists_invariant_complement_of_coprime_action
      (hG.to_subgroup J) hc σ W (fun g => hW g.val g.property)
    have hdimC := Submodule.finrank_add_eq_of_isCompl hC
    change Module.finrank F W + Module.finrank F C = Module.finrank F V at hdimC
    have hCW : C ⊓ W = ⊥ := hC.disjoint.symm.eq_bot
    have hCA : C ≤ A := by
      conv_lhs => rw [hsplit C hCinv, hCW, sup_bot_eq]
      exact inf_le_right
    have he : C = A := Submodule.eq_of_le_of_finrank_le hCA (show Module.finrank F A ≤ Module.finrank F C by omega)
    exact fun g hg => he ▸ hCinv ⟨g, hg⟩

/-- Outside the common stabilizer, an invariant intersection either lies
in a fixed subspace of rank at most two or contains a moving span that
consumes at least one fixed dimension. -/
theorem fixed_hyperplane_intersection_restrictions {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y J : Subgroup G) [Fintype Y]
    (hYJ : Y ≤ J) (ρ : G →* V ≃ₗ[ZMod p] V)
    (hd : Module.finrank (ZMod p) V = 4)
    (ha : Module.finrank (ZMod p) (linear_fixed_submodule Y ρ) = 3)
    (hn : ¬ ∀ g ∈ J, ∀ v ∈ linear_fixed_submodule Y ρ, ρ g v ∈ linear_fixed_submodule Y ρ) :
    let A := linear_fixed_submodule Y ρ
    let W := (subgroup_average Y ρ).ker
    ∃ U H : Submodule (ZMod p) A, Module.finrank (ZMod p) U ≤ 2 ∧
      0 < Module.finrank (ZMod p) H ∧
      ∀ D : Submodule (ZMod p) V, (∀ g ∈ J, ∀ v ∈ D, ρ g v ∈ D) →
        (¬ W ≤ D → D.comap A.subtype ≤ U) ∧ (W ≤ D → H ≤ D.comap A.subtype) := by
  classical
  let F := ZMod p
  let A := linear_fixed_submodule Y ρ
  let W := (subgroup_average Y ρ).ker
  let σ := ρ.comp J.subtype
  let M := invariantSpan σ W
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc Y
  have hAW := isCompl_fixed_averaging_kernel Y ρ hr
  have hdim := Submodule.finrank_add_eq_of_isCompl hAW
  change Module.finrank F A + Module.finrank F W = Module.finrank F V at hdim
  change Module.finrank F A = 3 at ha
  change Module.finrank F V = 4 at hd
  have hw : Module.finrank F W = 1 := by omega
  have hnW : ¬ ∀ g ∈ J, ∀ v ∈ W, ρ g v ∈ W := fun hw =>
    hn ((projection_preserves_fixed_iff_preserves_moving hG hc Y J hYJ ρ).mpr hw)
  change ¬ ∀ g ∈ J, ∀ v ∈ A, ρ g v ∈ A at hn
  push Not at hn
  obtain ⟨g, hg, v, hv, hgv⟩ := hn
  let U : Submodule F A := A.comap ((ρ g).toLinearMap.comp A.subtype)
  let H : Submodule F A := M.comap A.subtype
  have hUt : U ≠ ⊤ := by
    intro he
    have hm : (⟨v, hv⟩ : A) ∈ U := he ▸ Submodule.mem_top
    exact hgv hm
  have hU := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hUt)
  rw [finrank_top, ha] at hU
  have hWM : W ≤ M := le_invariantSpan σ W
  have hMne : M ≠ W := by
    intro he
    apply hnW
    intro j hj w hwi
    exact he ▸ invariantSpan_invariant σ W ⟨j, hj⟩ w (hWM hwi)
  have hMsplit : M = (M ⊓ A) ⊔ (M ⊓ W) := by
    have hh := (invariant_submodule_eq_fixed_sup_moving Y ρ hr M
      (fun j hj => invariantSpan_invariant σ W ⟨j, hYJ hj⟩)).1
    rwa [subgroup_average_range Y ρ hr] at hh
  have hH : H ≠ ⊥ := by
    intro hbot
    apply hMne
    have hh := congrArg (fun D : Submodule F A => D.map A.subtype) hbot
    change (M.comap A.subtype).map A.subtype = _ at hh
    rw [Submodule.map_comap_eq, Submodule.range_subtype, Submodule.map_bot, inf_comm] at hh
    simpa [hh, inf_eq_right.mpr hWM] using hMsplit
  refine ⟨U, H, show Module.finrank F U ≤ 2 by omega, Nat.pos_of_ne_zero (fun hz => hH (Submodule.finrank_eq_zero.mp hz)), ?_⟩
  intro D hD
  constructor
  · intro hnD
    have hDW : D ⊓ W = ⊥ := by
      by_contra hn
      have hh : 0 < Module.finrank F (D ⊓ W : Submodule F V) :=
        Nat.pos_of_ne_zero (fun hz => hn (Submodule.finrank_eq_zero.mp hz))
      have he := Submodule.eq_of_le_of_finrank_le (show D ⊓ W ≤ W from inf_le_right) (hw ▸ hh)
      exact hnD (he.symm.le.trans inf_le_left)
    have hsplit := (invariant_submodule_eq_fixed_sup_moving Y ρ hr D
      (fun j hj => hD j (hYJ hj))).1
    rw [subgroup_average_range Y ρ hr, hDW, sup_bot_eq] at hsplit
    have hDA : D ≤ A := hsplit.le.trans inf_le_right
    intro u hu
    exact hDA (hD g hg u.val hu)
  · intro hWD
    exact Submodule.comap_mono (invariantSpan_le σ hWD (fun j => hD j.val j.property))

/-- A rank-at-most-two subspace of a three-dimensional fixed space
carries at most a field-size multiple of the fixed-plane weight. -/
theorem sum_hyperplane_weights_of_subspaces_below_plane {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (U : Submodule (ZMod p) V) [Fintype (Submodule (ZMod p) U)]
    (hU : Module.finrank (ZMod p) U ≤ 2) :
    (∑ D : Submodule (ZMod p) U, p ^ (3 - Module.finrank (ZMod p) D)) ≤
      p * (2 * p ^ 2 + p + 1) := by
  let F := ZMod p
  let I := Submodule F U
  by_cases he : Module.finrank F U = 2
  · have hs := sum_codimension_weights_le_of_finrank_two (V := U) (p := p) he
    refine le_trans ?_ (Nat.mul_le_mul_left p hs)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro D _
    have hd : Module.finrank F (D : I) ≤ 2 := (Submodule.finrank_le D).trans hU
    rw [← pow_succ']
    apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    change 3 - Module.finrank F D ≤ 2 - Module.finrank F D + 1
    omega
  · have hc := card_submodule_le_two_of_finrank_le_one (V := U) (p := p)
      (show Module.finrank F U ≤ 1 by change Module.finrank F U ≤ 2 at hU; omega)
    have hsum : (∑ D : I, p ^ (3 - Module.finrank F D)) ≤ Nat.card I * p ^ 3 := by
      calc
        _ ≤ ∑ _ : I, p ^ 3 := Finset.sum_le_sum (fun _ _ =>
          Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
        _ = _ := by simp [Nat.card_eq_fintype_card]
    refine hsum.trans ((Nat.mul_le_mul_right _ hc).trans ?_)
    calc
      2 * p ^ 3 = p * (2 * p ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left p (by omega)

/-- Subspaces containing a fixed positive-dimensional subspace carry
at most the fixed-plane weight in a three-dimensional space. -/
theorem sum_hyperplane_weights_of_subspaces_above_nonzero {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (H : Submodule (ZMod p) V) [Fintype (Set.Ici H)]
    (hd : Module.finrank (ZMod p) V = 3) (hH : 0 < Module.finrank (ZMod p) H) :
    (∑ D : Set.Ici H, p ^ (3 - Module.finrank (ZMod p) (D.val : Submodule (ZMod p) V))) ≤
      2 * p ^ 2 + p + 1 := by
  let F := ZMod p
  let Q := V ⧸ H
  let I := Submodule F Q
  let : Finite Q := Finite.of_surjective H.mkQ H.mkQ_surjective
  let : Fintype I := Fintype.ofFinite _
  let e := H.comapMkQRelIso.toEquiv
  let w (D : Set.Ici H) := p ^ (3 - Module.finrank F (D.val : Submodule F V))
  have he (D : I) : w (e D) = p ^ (Module.finrank F Q - Module.finrank F D) := by
    let D' := (e D).val
    have hh := D'.finrank_quotient_add_finrank
    change Module.finrank F (V ⧸ D') + Module.finrank F D' = Module.finrank F V at hh
    change Module.finrank F V = 3 at hd
    rw [hd] at hh
    have hcard := (Submodule.quotientQuotientEquivQuotient H D' (e D).property).finrank_eq
    change Module.finrank F (Q ⧸ D'.map H.mkQ) = Module.finrank F (V ⧸ D') at hcard
    have hm : D'.map H.mkQ = D := H.comapMkQRelIso.symm_apply_apply D
    rw [hm] at hcard
    have hD := D.finrank_quotient_add_finrank
    change Module.finrank F (Q ⧸ D) + Module.finrank F D = Module.finrank F Q at hD
    change p ^ (3 - Module.finrank F D') = p ^ (Module.finrank F Q - Module.finrank F D)
    congr 1
    omega
  change (∑ D : Set.Ici H, w D) ≤ _
  rw [← Equiv.sum_comp e w, Finset.sum_congr rfl (fun D _ => he D)]
  have hh := H.finrank_quotient_add_finrank
  change Module.finrank F Q + Module.finrank F H = Module.finrank F V at hh
  change Module.finrank F V = 3 at hd
  change 0 < Module.finrank F H at hH
  by_cases hq : Module.finrank F Q = 2
  · rw [hq]
    exact sum_codimension_weights_le_of_finrank_two (V := Q) (p := p) hq
  · have hc := card_submodule_le_two_of_finrank_le_one (V := Q) (p := p)
      (show Module.finrank F Q ≤ 1 by omega)
    calc
      _ ≤ ∑ _ : I, p ^ 1 := Finset.sum_le_sum (fun _ _ =>
        Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
      _ = Nat.card I * p := by simp [Nat.card_eq_fintype_card]
      _ ≤ 2 * p := Nat.mul_le_mul_right _ hc
      _ ≤ _ := by nlinarith [(Fact.out : p.Prime).two_le]

/-- If the bottom fixes a hyperplane, projections moving that hyperplane
fit the central subspace count in relative dimension four. -/
theorem split_projection_fiber_le_of_nonstabilizing_fixed_hyperplane
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4)
    (ha : Module.finrank (ZMod p) (linear_fixed_submodule Y (quotientModuleAction ρ L hL)) = 3)
    (J : Subgroup G)
    (hn : ¬ J ≤ linearSubspaceStabilizer (quotientModuleAction ρ L hL)
      (linear_fixed_submodule Y (quotientModuleAction ρ L hL))) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      Nat.card (Submodule (ZMod p) (V ⧸ L)) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Y := Fintype.ofFinite _
  let W := (subgroup_average Y β).ker
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let : Fintype T := Fintype.ofFinite _
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
  change (∑ z : T, splitCoordinateMultiplicity Y ρ L z.val) ≤ _
  by_cases hYJ : Y ≤ J
  swap
  · let : IsEmpty T := ⟨fun z => hYJ (z.property ▸ z.val.property.1)⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact Nat.zero_le _
  have hn' : ¬ ∀ g ∈ J, ∀ v ∈ A, β g v ∈ A := by
    intro h
    apply hn
    intro g hg
    exact ⟨h g hg, h g⁻¹ (J.inv_mem hg)⟩
  obtain ⟨U, H, hU, hH, hfamily⟩ := fixed_hyperplane_intersection_restrictions hG hc Y J hYJ β hd ha hn'
  obtain ⟨f, hf, hweight⟩ := exists_weighted_bottom_fixed_coordinate_embedding hG hc Y ρ L hL J
  let X (z : T) : Submodule F Q := z.val.val.2.map L.mkQ
  have hX (z : T) : ∀ g ∈ J, ∀ v ∈ X z, β g v ∈ X z := by
    intro g hg v hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_map.mpr ⟨ρ g u, z.val.property.2.2 g (z.property.symm ▸ hg) u hu, rfl⟩
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc Y
  have hc' := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel Y β hr)
  change Module.finrank F A + Module.finrank F W = Module.finrank F Q at hc'
  change Module.finrank F A = 3 at ha
  change Module.finrank F Q = 4 at hd
  have hW : Module.finrank F W = 1 := by omega
  have htop (z : T) (hz : W ≤ X z) : (f z).1 = ⊤ := by
    rw [(hweight z).1]
    exact top_unique fun w _ => hz w.property
  have hbot (z : T) (hz : ¬ W ≤ X z) : (f z).1 = ⊥ := by
    by_contra h
    have hpos : 0 < Module.finrank F (f z).1 :=
      Nat.pos_of_ne_zero (fun he => h (Submodule.finrank_eq_zero.mp he))
    have ht : (f z).1 = ⊤ := Submodule.eq_top_of_finrank_eq
      (by
        have hle : Module.finrank F (f z).1 ≤ Module.finrank F W := Submodule.finrank_le _
        change Module.finrank F (f z).1 = Module.finrank F W
        omega)
    rw [(hweight z).1] at ht
    change (X z).comap W.subtype = ⊤ at ht
    apply hz
    intro v hv
    have hm : (⟨v, hv⟩ : W) ∈ (X z).comap W.subtype := ht ▸ Submodule.mem_top
    exact hm
  have hlo (z : T) (hz : ¬ W ≤ X z) : (f z).2 ≤ U := by
    rw [(hweight z).1]
    exact (hfamily (X z) (hX z)).1 hz
  have hhi (z : T) (hz : W ≤ X z) : H ≤ (f z).2 := by
    rw [(hweight z).1]
    exact (hfamily (X z) (hX z)).2 hz
  let I := Submodule F U
  let N := Set.Ici H
  let : Fintype I := Fintype.ofFinite _
  let : Fintype N := Fintype.ofFinite _
  let g (z : T) : I ⊕ N :=
    if hz : W ≤ X z then Sum.inr ⟨(f z).2, hhi z hz⟩
    else Sum.inl ((f z).2.comap U.subtype)
  have hrec (z : T) (hz : ¬ W ≤ X z) :
      ((f z).2.comap U.subtype).map U.subtype = (f z).2 := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr (hlo z hz)]
  have hg : Function.Injective g := by
    intro x y he
    by_cases hx : W ≤ X x <;> by_cases hy : W ≤ X y
    · simp only [g, dif_pos hx, dif_pos hy, Sum.inr.injEq] at he
      exact hf (Prod.ext ((htop x hx).trans (htop y hy).symm) (congrArg Subtype.val he))
    · simp [g, hx, hy] at he
    · simp [g, hx, hy] at he
    · simp only [g, dif_neg hx, dif_neg hy, Sum.inl.injEq] at he
      have hh := congrArg (fun D : I => D.map U.subtype) he
      rw [hrec x hx, hrec y hy] at hh
      exact hf (Prod.ext ((hbot x hx).trans (hbot y hy).symm) hh)
  let weight : I ⊕ N → ℕ := Sum.elim
    (fun D => p ^ (3 - Module.finrank F D))
    (fun D => p ^ (3 - Module.finrank F (D.val : Submodule F A)))
  have hb (z : T) : splitCoordinateMultiplicity Y ρ L z.val ≤ weight (g z) := by
    have hh := (hweight z).2
    rw [ha] at hh
    by_cases hz : W ≤ X z
    · simpa only [g, dif_pos hz, weight, Sum.elim_inr] using hh
    · have he := (Submodule.comapSubtypeEquivOfLe (hlo z hz)).finrank_eq
      change Module.finrank F ((f z).2.comap U.subtype) = Module.finrank F (f z).2 at he
      simpa only [g, dif_neg hz, weight, Sum.elim_inl, he] using hh
  have hl := sum_hyperplane_weights_of_subspaces_below_plane (p := p) U hU
  have hh := sum_hyperplane_weights_of_subspaces_above_nonzero (p := p) H ha hH
  have hcap : p * (2 * p ^ 2 + p + 1) + (2 * p ^ 2 + p + 1) ≤ Nat.card (Submodule F Q) := by
    refine le_trans ?_ (three_line_weight_le_card_submodules_finrank_four hd)
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
    nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 4)]
  calc
    _ ≤ ∑ z : T, weight (g z) := Finset.sum_le_sum (fun z _ => hb z)
    _ = ∑ z ∈ Finset.univ.image g, weight z := by rw [Finset.sum_image hg.injOn]
    _ ≤ ∑ z : I ⊕ N, weight z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := by
      rw [Fintype.sum_sum_type]
      exact (Nat.add_le_add hl hh).trans hcap

/-- If the bottom-fixed hyperplane has a proper stabilizer, confine the
heavier fibers there and realize their weights in a scalar model. -/
theorem split_prime_power_total_comparison_four_of_proper_fixed_hyperplane_stabilizer
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod q) = 1)
    (ha : Module.finrank (ZMod p) (linear_fixed_submodule Y (quotientModuleAction ρ L hL)) = 3)
    (hproper : linearSubspaceStabilizer (quotientModuleAction ρ L hL)
      (linear_fixed_submodule Y (quotientModuleAction ρ L hL)) ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  have hp : 3 ≤ p := by
    have hdiv' : q ∣ p - 1 := by simpa [Nat.card_eq_fintype_card, ZMod.card] using hdiv
    have hq := (Fact.out : q.Prime).two_le
    have hle := Nat.le_of_dvd (by have := (Fact.out : p.Prime).one_lt; omega) hdiv'
    omega
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  have hYS : Y ≤ linearSubspaceStabilizer β A := by
    intro g hg
    exact ⟨fun v hv => (hv g hg).symm ▸ hv,
      fun v hv => (hv g⁻¹ (Y.inv_mem hg)).symm ▸ hv⟩
  exact split_prime_power_total_comparison_of_codimension_weights_and_proper_subgroup
    hc Y ρ L (fun g _ => hL g) hi ψ hψ _ hYS hproper
    (split_projection_fiber_le_of_nonstabilizing_fixed_hyperplane hp hG hc Y ρ L hL hi hd ha)

/-- Adjoining a central line pays for the line on which the bottom acts. -/
theorem split_prime_power_total_comparison_four_of_bottom_line_scalar
    {G V U : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    [AddCommGroup U] [Finite U] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    [Module (ZMod p) V] [Module (ZMod p) U]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (U × ZMod p))
    (hU : Module.finrank (ZMod p) U = 3) (hm : orderOf (p : ZMod q) = 1)
    (σ : G →* U ≃ₗ[ZMod p] U) (χ : G →* (ZMod p)ˣ)
    (he : ∀ g v, e (quotientModuleAction ρ L hL g v) = (σ g (e v).1, (χ g : ZMod p) * (e v).2))
    (y : Y) (hy : σ y.val = 1) (hχ : χ y.val ≠ 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let E' := Multiplicative U ⋊[linearActionMulAut σ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let h0 : ∀ g, ∀ v ∈ (⊥ : Submodule F U), σ g v ∈ (⊥ : Submodule F U) := by
    intro g v hv
    rw [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  let B' := splitCoordinateSubgroup Y σ ⊥ (fun g _ => h0 g)
  have hU' : Module.finrank F (U ⧸ (⊥ : Submodule F U)) = 3 :=
    ((⊥ : Submodule F U).quotEquivOfEqBot rfl).finrank_eq.trans hU
  have hcomparison :
      ∃ (D : Type u) (_ : Group D), Nat.card D = B'.index ∧
        Nat.card {K : Subgroup E' // B' ≤ K} ≤ Nat.card (Subgroup D) := by
    by_cases hq₂ : q = 2
    · subst q
      exact split_prime_power_total_comparison_three_of_invariant_binary hG hc Y σ ⊥ h0 hi hU' hm
    by_cases hq₃ : q = 3
    · subst q
      exact split_prime_power_total_comparison_three_of_invariant_ternary hG hc Y σ ⊥ h0 hi hU' hm
    have hq := (Fact.out : q.Prime).two_le
    exact split_prime_power_total_comparison_three_of_invariant_of_projected_prime_gt_three
      hG hc Y σ ⊥ h0 hi hU' hm (by omega)
  obtain ⟨D, _, hD, hcount⟩ := hcomparison
  let W := Multiplicative F
  have hidx' : B'.index = p ^ 3 * Y.index := by
    have htop : splitKernelIntersection σ (⊤ : Subgroup E') = ⊤ := by
      ext x
      simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
    rw [← Subgroup.relIndex_top_right, splitSubgroup_relIndex σ B' ⊤ le_top,
      splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
      Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
      Subgroup.relIndex_top_right, htop, finrank_top, hU, finrank_bot, Nat.sub_zero]
  have hidx : B.index = p ^ 4 * Y.index := by
    have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
      ext x
      simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
    have hd : Module.finrank F (V ⧸ L) = 4 := by
      rw [e.finrank_eq, Module.finrank_prod, hU, Module.finrank_self]
    have hdim := L.finrank_quotient_add_finrank
    change Module.finrank F (V ⧸ L) + Module.finrank F L = Module.finrank F V at hdim
    rw [hd] at hdim
    rw [← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
      splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
      Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
      Subgroup.relIndex_top_right, htop, finrank_top,
      show Module.finrank F V - Module.finrank F L = 4 by omega]
  have hD' : Nat.card D = p ^ 3 * Y.index := hD.trans hidx'
  let : Finite D := Nat.finite_of_card_ne_zero (by rw [hD', hi]; exact mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (pow_ne_zero _ (Fact.out : q.Prime).ne_zero))
  have hw : Nat.card W = p := by
    change Nat.card F = p
    rw [Nat.card_eq_fintype_card, ZMod.card]
  let k (b : Bool) : Subgroup W := if b then ⊤ else ⊥
  let j (z : Subgroup D × Bool) : Subgroup (D × W) := z.1.prod (k z.2)
  have hj : Function.Injective j := by
    intro x z hh
    have h₁ : x.1 = z.1 := by
      ext d
      have h := SetLike.ext_iff.mp hh (d, 1)
      simpa only [j, Subgroup.mem_prod, Subgroup.one_mem, and_true] using h
    have h₂ : k x.2 = k z.2 := by
      ext w
      have h := SetLike.ext_iff.mp hh (1, w)
      simpa only [j, Subgroup.mem_prod, Subgroup.one_mem, true_and] using h
    refine Prod.ext h₁ ?_
    have hne : (⊥ : Subgroup W) ≠ ⊤ := bot_ne_top
    cases hx : x.2 <;> cases hz : z.2
    · rfl
    · exact (hne (by simpa only [k, hx, hz, Bool.false_eq_true, if_false, if_true] using h₂)).elim
    · exact (hne (by simpa only [k, hx, hz, Bool.false_eq_true, if_false, if_true] using h₂.symm)).elim
    · rfl

  refine ⟨D × W, inferInstance, ?_, ?_⟩
  · rw [Nat.card_prod, hD', hw, hidx]
    ring
  · have hprod := Nat.card_le_card_of_injective j hj
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.mul_comm] at hprod
    exact (split_interval_card_le_twice_plane_of_bottom_line_scalar hG hc Y ρ L hL hi e σ χ he y hy hχ).trans
      ((Nat.mul_le_mul_left 2 hcount).trans hprod)

/-- A bottom-fixed hyperplane admits the four-dimensional comparison at order one. -/
theorem split_prime_power_total_comparison_four_of_invariant_fixed_rank_three
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod q) = 1)
    (ha : Module.finrank (ZMod p) (linear_fixed_submodule Y (quotientModuleAction ρ L hL)) = 3) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let A := linear_fixed_submodule Y β
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Y := Fintype.ofFinite _
  let W := (subgroup_average Y β).ker
  by_cases hs : linearSubspaceStabilizer β A = ⊤
  swap
  · exact split_prime_power_total_comparison_four_of_proper_fixed_hyperplane_stabilizer hG hc Y ρ L hL hi hd hm ha hs
  have hA (g : G) : ∀ v ∈ A, β g v ∈ A :=
    (show g ∈ linearSubspaceStabilizer β A from hs ▸ Subgroup.mem_top g).1
  have hW (g : G) : ∀ v ∈ W, β g v ∈ W :=
    (projection_preserves_fixed_iff_preserves_moving hG hc Y ⊤ le_top β).mp
      (fun j _ => hA j) g (Subgroup.mem_top g)
  have hr := pgroup_subgroup_card_cast_ne_zero hG hc Y
  have hAW := isCompl_fixed_averaging_kernel Y β hr
  have hdim := Submodule.finrank_add_eq_of_isCompl hAW
  change Module.finrank F A + Module.finrank F W = Module.finrank F Q at hdim
  change Module.finrank F A = 3 at ha
  change Module.finrank F Q = 4 at hd
  have hw : Module.finrank F W = 1 := by omega
  let eW : W ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (hw.trans (Module.finrank_self F).symm)
  obtain ⟨χ, hχ⟩ := exists_scalar_character_of_invariant_line β W hW eW
  let σ := restrictLinearAction β A hA
  let c := A.prodEquivOfIsCompl W hAW
  let e := c.symm.trans ((LinearEquiv.refl F A).prodCongr eW)
  have he (g : G) (v : Q) : e (β g v) = (σ g (e v).1, (χ g : F) * (e v).2) := by
    obtain ⟨⟨u, w⟩, rfl⟩ := c.surjective v
    let z : A × W := (⟨β g u, hA g u u.property⟩, ⟨β g w, hW g w w.property⟩)
    have hz : β g (c (u, w)) = c z := by
      change β g ((u : Q) + w) = β g u + β g w
      rw [map_add]
    rw [hz]
    change ((c.symm (c z)).1, eW (c.symm (c z)).2) =
      (σ g (c.symm (c (u, w))).1, (χ g : F) * eW (c.symm (c (u, w))).2)
    rw [c.symm_apply_apply, c.symm_apply_apply]
    exact Prod.ext rfl (hχ g w)
  have hy : ∃ y : Y, χ y.val ≠ 1 := by
    by_contra hn
    push Not at hn
    have hWA : W ≤ A := by
      intro w hw' g hg
      have hh := hχ g ⟨w, hw'⟩
      rw [hn ⟨g, hg⟩, Units.val_one, one_mul] at hh
      exact congrArg Subtype.val (eW.injective hh)
    have hz : W = ⊥ := le_antisymm (hAW.disjoint hWA le_rfl) bot_le
    rw [hz, finrank_bot] at hw
    contradiction
  obtain ⟨y, hy⟩ := hy
  have hσ : σ y.val = 1 := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change β y.val v.val = v.val
    exact v.property y.val y.property
  exact split_prime_power_total_comparison_four_of_bottom_line_scalar
    hG hc Y ρ L hL hi e ha hm σ χ he y hσ hy

/-- Lift the fixed-hyperplane case through a transitive Sylow restriction. -/
theorem coprime_prime_power_total_comparison_four_of_invariant_fixed_rank_three
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hm : orderOf (p : ZMod q) = 1) (P : Sylow q G)
    (hstable :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      ∀ g, ∀ v ∈ L, ρ g v ∈ L)
    (hY :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
      let Y := (B.map S.rightHom).subgroupOf (P : Subgroup G)
      Module.finrank (ZMod p) (linear_fixed_submodule Y (quotientModuleAction ρ L hstable)) = 3) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨_, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_four_of_invariant_fixed_rank_three P.isPGroup' hc Y ρ L hstable hy hd hm hY
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- Rank-one intersections already provide a large supplement in the scalar four-space. -/
theorem scalar_four_space_codimension_supplement_ge {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    [Fintype (Submodule (ZMod p) V)] (hd : Module.finrank (ZMod p) V = 4) :
    let F := ZMod p
    let C := Nat.card (Submodule F V)
    let R := ∑ D : Submodule F V, p ^ (Module.finrank F V - Module.finrank F D)
    p ^ 3 * (p ^ 3 - 1) ≤ R - C := by
  classical
  let F := ZMod p
  let I := Submodule F V
  change Module.finrank F V = 4 at hd
  have hp := (Fact.out : p.Prime).pos
  have hline := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := 1)
    (show 1 ≤ Module.finrank F V by omega)
  rw [hd, one_mul] at hline
  change p ^ 3 ≤ Nat.card {D : I // Module.finrank F D = 1} at hline
  have hw (D : I) : (1 : ℕ) + (if Module.finrank F D = 1 then p ^ 3 - 1 else 0) ≤
      p ^ (Module.finrank F V - Module.finrank F D) := by
    by_cases h : Module.finrank F D = 1
    · rw [hd, h, if_pos rfl]
      change 1 + (p ^ 3 - 1) ≤ p ^ 3
      have hp₃ : 0 < p ^ 3 := pow_pos hp _
      omega
    · rw [if_neg h, add_zero]
      exact Nat.one_le_pow _ _ hp
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun D _ => hw D)
  rw [Finset.sum_add_distrib] at hs
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_id, mul_one] at hs
  have hmul := Nat.mul_le_mul_right (p ^ 3 - 1) hline
  change _ ≤ (∑ D : I, p ^ (Module.finrank F V - Module.finrank F D)) - Nat.card I
  omega

/-- A quarter of the scalar supplement pays for every three-moving-line
fiber once three coordinates are marked. -/
theorem four_times_three_line_fiber_weight_le_scalar_supplement
    {V : Type*} [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    [Fintype (Submodule (ZMod p) V)] (hp : 3 ≤ p) (hd : Module.finrank (ZMod p) V = 4) :
    let F := ZMod p
    let C := Nat.card (Submodule F V)
    let R := ∑ D : Submodule F V, p ^ (Module.finrank F V - Module.finrank F D)
    4 * (2 * (p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p))) ≤ 3 * (R - C) := by
  refine le_trans ?_ (Nat.mul_le_mul_left 3 (scalar_four_space_codimension_supplement_ge hd))
  have hs : p ^ 3 * (p ^ 3 - 1) = p ^ 6 - p ^ 3 := by
    rw [Nat.mul_sub_left_distrib, ← pow_add, mul_one]
  rw [hs]
  have hle : p ^ 3 ≤ p ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  zify [hle]
  obtain ⟨x, h⟩ := Nat.exists_eq_add_of_le hp
  have hh : (p : ℤ) = 3 + x := by exact_mod_cast h
  rw [hh]
  nlinarith [Nat.zero_le x, sq_nonneg (x : ℤ), pow_nonneg (show (0 : ℤ) ≤ x by positivity) 3,
    pow_nonneg (show (0 : ℤ) ≤ x by positivity) 4,
    pow_nonneg (show (0 : ℤ) ≤ x by positivity) 5,
    pow_nonneg (show (0 : ℤ) ≤ x by positivity) 6]

open Classical in
private theorem nat_card_subtype_eq_sum_indicator {T : Type*} [Fintype T] (A : T → Prop) :
      Nat.card {x : T // A x} = ∑ x : T, if A x then (1 : ℕ) else 0 := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

/-- If each of four marks can pay one quarter of a uniform supplement,
one mark with maximal count pays the combined excess. -/
theorem exists_mark_bounding_four_weight_sum {I : Type*} [Fintype I]
    (P : Fin 4 → I → Prop) (w : I → ℕ) (C R : ℕ)
    (h : ∀ J, 4 * w J ≤ 4 * C + R * Nat.card {k : Fin 4 // P k J}) :
    ∃ k : Fin 4, (∑ J, w J) ≤ C * Nat.card I + R * Nat.card {J : I // P k J} := by
  classical
  let c (k : Fin 4) := Nat.card {J : I // P k J}
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) c Finset.univ_nonempty
  have hswap : (∑ J : I, Nat.card {j : Fin 4 // P j J}) = ∑ j : Fin 4, c j := by
    simp only [c, nat_card_subtype_eq_sum_indicator]
    exact Finset.sum_comm
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun J _ => h J)
  rw [Finset.sum_add_distrib] at hs
  have hs' : 4 * (∑ J, w J) ≤ 4 * (∑ _ : I, C) + R * ∑ J : I, Nat.card {j : Fin 4 // P j J} := by
    simpa only [Finset.mul_sum] using hs
  rw [hswap] at hs'
  clear hs
  have hmax : (∑ j : Fin 4, c j) ≤ 4 * c k :=
    (Finset.sum_le_sum (fun j hj => hk j hj)).trans_eq (by simp)
  have hh := Nat.mul_le_mul_left R hmax
  refine ⟨k, Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 4)⟩
  rw [Nat.mul_add]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_id] at hs'
  change _ ≤ 4 * (C * Nat.card I) + 4 * (R * c k)
  have hleft : 4 * (Nat.card I * C) = 4 * (C * Nat.card I) := by ring
  exact hs'.trans (Nat.add_le_add hleft.le (hh.trans_eq (by ring)))

/-- Every four-space fiber uses at most its moving rank's share of
the scalar supplement. -/
theorem split_projection_fiber_scaled_by_moving_rank_in_four {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod q) = 1)
    (J : Subgroup G) [Fintype (⊤ : Subgroup J)] [Fintype (Submodule (ZMod p) (V ⧸ L))] :
    let F := ZMod p
    let Q := V ⧸ L
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    let C := Nat.card (Submodule F Q)
    let R := ∑ D : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F D)
    let W := (subgroup_average (⊤ : Subgroup J) (saturatedProjectionAction ρ L J)).ker
    4 * Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤
      4 * C + (R - C) * Module.finrank F W := by
  let F := ZMod p
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let C := Nat.card (Submodule F Q)
  let R := ∑ D : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F D)
  let M := invariantSpan (ρ.comp J.subtype) L
  let τ := saturatedProjectionAction ρ L J
  let W := (subgroup_average (⊤ : Subgroup J) τ).ker
  let A := linear_fixed_submodule (⊤ : Subgroup J) τ
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
  let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
  let S := Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J}
  have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J) hc (⊤ : Subgroup J)
  have he := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
  change Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) at he
  have hdim := finrank_quotient_le_of_le (le_invariantSpan (ρ.comp J.subtype) L)
  change Module.finrank F (V ⧸ M) ≤ Module.finrank F Q at hdim
  change Module.finrank F Q = 4 at hd
  have hcases : Module.finrank F W = 0 ∨ Module.finrank F W = 1 ∨
      Module.finrank F W = 2 ∨ Module.finrank F W = 3 ∨ Module.finrank F W = 4 := by omega
  change 4 * S ≤ 4 * C + (R - C) * Module.finrank F W
  have hcentral (h : S ≤ C) : 4 * S ≤ 4 * C + (R - C) * Module.finrank F W :=
    (Nat.mul_le_mul_left 4 h).trans (Nat.le_add_right _ _)
  rcases hcases with h | h | h | h | h
  · have hker := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
    have hτ : τ = 1 := by
      have hfix (v : V ⧸ M) : subgroup_average (⊤ : Subgroup J) τ v = v :=
        hker (subgroup_average_eq_self_of_fixed _ τ hr _ (subgroup_average_fixed _ τ v))
      ext g v
      change τ g v = v
      have hh := subgroup_average_fixed (⊤ : Subgroup J) τ v ⟨g, Subgroup.mem_top g⟩
      change τ g (subgroup_average (⊤ : Subgroup J) τ v) =
        subgroup_average (⊤ : Subgroup J) τ v at hh
      rwa [hfix] at hh
    apply hcentral
    dsimp [S, B, E]
    rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
    exact split_inactive_projection_coordinate_sum_le Y ρ L J hτ
  · apply hcentral
    dsimp [S, B, E]
    rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
    exact split_projection_coordinate_sum_le_of_one_moving_line hG hc Y ρ L ((by decide : 3 ≤ 4).trans hd.ge) hm J h
  · exact hcentral (split_projection_fiber_le_of_two_moving_lines_in_four hp hG hc Y ρ L hL hi hd hm J h)
  · let r := p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)
    have hA := card_submodule_le_two_of_finrank_le_one (V := A) (show Module.finrank F A ≤ 1 by omega)
    have hs := split_projection_coordinate_sum_le_of_three_moving_blocks hG hc Y ρ L J
      (by omega) (by rw [hm, mul_one]; exact h)
    change _ ≤ Nat.card (Submodule F A) *
      (p ^ (3 * orderOf (p : ZMod q)) + 1 +
        (p ^ (2 * orderOf (p : ZMod q)) + p ^ orderOf (p : ZMod q) + 1) *
        (p ^ (2 * orderOf (p : ZMod q)) + p ^ orderOf (p : ZMod q))) at hs
    rw [hm, mul_one, mul_one, pow_one] at hs
    have hS : S ≤ 2 * r := by
      dsimp [S, B, E]
      rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L hL hi J]
      exact hs.trans (Nat.mul_le_mul_right _ hA)
    have hgap := four_times_three_line_fiber_weight_le_scalar_supplement (V := Q) hp hd
    change 4 * (2 * r) ≤ 3 * (R - C) at hgap
    rw [h, Nat.mul_comm (R - C)]
    exact (Nat.mul_le_mul_left 4 hS).trans (hgap.trans (Nat.le_add_left _ _))
  · have hS : S ≤ R := split_projection_fiber_le_of_full_codimension_weights hc Y ρ L hL hi J
    rw [h, Nat.mul_comm (R - C), ← Nat.mul_add]
    have hCR : C ≤ R := by
      change Nat.card (Submodule F Q) ≤ _
      rw [Nat.card_eq_fintype_card]
      calc
        _ = ∑ _ : Submodule F Q, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    exact Nat.mul_le_mul_left _ (hS.trans (by omega))

/-- A nontrivial cyclic mark realizes the full scalar codimension supplement. -/
theorem split_prime_power_total_comparison_of_full_codimension_weights_and_marked_character
    {G V : Type u} {A : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    [Group A] [Finite A] [IsCyclic A] [Nontrivial A]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    [Fintype (Submodule (ZMod p) (V ⧸ L))]
    (ψ : Multiplicative (ZMod q) →* (ZMod p)ˣ) (hψ : Function.Injective ψ)
    (χ : G →* A) (hχsurj : Function.Surjective χ) (hYχ : Y ≤ χ.ker)
    (hsource : let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      let I := {J : Subgroup G // Y ≤ J}
      let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
      let n₀ := ∑ D : Submodule (ZMod p) (V ⧸ L), p ^ (Module.finrank (ZMod p) (V ⧸ L) - Module.finrank (ZMod p) D)
      Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card I + (n₀ - C) *
        Nat.card {J : I // ¬ J.val ≤ χ.ker}) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let I := {J : Subgroup G // Y ≤ J}
  let C := Nat.card (Submodule F Q)
  let n₀ := ∑ D : Submodule (ZMod p) (V ⧸ L), p ^ (Module.finrank (ZMod p) (V ⧸ L) - Module.finrank (ZMod p) D)
  let P (J : Subgroup G) := ¬ J ≤ χ.ker
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  have ha : a ≠ 0 := by
    intro he
    have ht : Y = ⊤ := Subgroup.index_eq_one.mp (by simpa only [he, pow_zero] using hi)
    have hsub : (⊤ : Subgroup G) ≤ χ.ker := ht ▸ hYχ
    obtain ⟨x, hx⟩ := exists_ne (1 : A)
    obtain ⟨g, rfl⟩ := hχsurj x
    exact hx (MonoidHom.mem_ker.mp (hsub (Subgroup.mem_top g)))
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  obtain ⟨i, hiMark⟩ := cyclic_character_projection_embedding hG χ hχsurj Y hYχ hi
  let T := Multiplicative ((Fin b → ZMod q) × ZMod q)
  let c : Submodule (ZMod q) ((Fin b → ZMod q) × ZMod q) ≃ Subgroup T :=
    (AddSubgroup.toZModSubmodule q).symm.toEquiv.trans AddSubgroup.toSubgroup.toEquiv
  let ι := i.trans c.toEmbedding
  let pr : T →* Multiplicative (ZMod q) :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
        map_one' := rfl, map_mul' := fun _ _ => rfl }
  let γ := ψ.comp pr
  let α := (extensionFieldUnitAction F F Q).comp γ
  let D := Multiplicative Q ⋊[linearActionMulAut α] T
  have hmark (J : I) (hJ : P J.val) : γ.comp (ι J).subtype ≠ 1 := by
    intro hh
    apply hJ
    apply (hiMark J).2.mp
    intro x hx
    have hx' : Multiplicative.ofAdd x ∈ ι J := hx
    have heq := DFunLike.congr_fun hh (⟨Multiplicative.ofAdd x, hx'⟩ : ι J)
    change ψ (Multiplicative.ofAdd x.2) = 1 at heq
    exact LinearMap.mem_ker.mpr (show x.2 = 0 from hψ (heq.trans (map_one ψ).symm))
  let η (J : {J : I // P J.val}) : {U : Subgroup T // γ.comp U.subtype ≠ 1} :=
    ⟨ι J.val, hmark J.val J.property⟩
  have hi₀ := Nat.card_le_card_of_injective η
    (fun _ _ h => Subtype.ext (ι.injective (congrArg Subtype.val h)))
  have hi₁ := Finite.card_le_of_embedding ι
  have hT : Nat.card T = q ^ (b + 1) := by
    change Nat.card ((Fin b → ZMod q) × ZMod q) = _
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod q), ZMod.card, pow_succ]
  change Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card I + (n₀ - C) * Nat.card {J : I // P J.val} at hsource
  have hcount := (hsource.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hi₁) (Nat.mul_le_mul_left _ hi₀))).trans
    (scalar_model_card_ge_of_codimension_weights hc hT γ)
  refine ⟨D, inferInstance, ?_, hcount⟩
  let : Fintype Q := Fintype.ofFinite _
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hT,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, show Y.index = q ^ (b + 1) from hi, htop, finrank_top]
  exact congrArg (· * q ^ (b + 1)) hQ

/-- The scalar comparison also handles a trivial mark via the central model. -/
theorem split_prime_power_total_comparison_of_full_codimension_weights_of_cyclic_mark {G V : Type u} {A : Type*} [Group A] [Finite A] [IsCyclic A]
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    [Fintype (Submodule (ZMod p) (V ⧸ L))] (hm : orderOf (p : ZMod q) = 1)
    (χ : G →* A) (hY : χ.comp Y.subtype = 1)
    (hsource : let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L hL
      let I := {J : Subgroup G // Y ≤ J}
      let C := Nat.card (Submodule (ZMod p) (V ⧸ L))
      let R := ∑ D : Submodule (ZMod p) (V ⧸ L), p ^ (Module.finrank (ZMod p) (V ⧸ L) - Module.finrank (ZMod p) D)
      Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card I + (R - C) *
        Nat.card {J : I // χ.comp J.val.subtype ≠ 1}) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L hL
  let Q := V ⧸ L
  let I := {J : Subgroup G // Y ≤ J}
  let C := Nat.card (Submodule F Q)
  let R := ∑ D : Submodule (ZMod p) (V ⧸ L), p ^ (Module.finrank (ZMod p) (V ⧸ L) - Module.finrank (ZMod p) D)
  let D := Multiplicative Q × Multiplicative (Fin a → ZMod q)
  let P (J : I) := χ.comp J.val.subtype ≠ 1
  change Nat.card {U : Subgroup E // B ≤ U} ≤ C * Nat.card I + (R - C) *
    Nat.card {J : I // P J} at hsource
  have hcentral (hh : (R - C) * Nat.card {J : I // P J} = 0) :
      Nat.card D = B.index ∧ Nat.card {U : Subgroup E // B ≤ U} ≤ Nat.card (Subgroup D) := by
    apply split_prime_power_total_comparison_of_count_bound Y ρ L hL hi
    rw [hh, add_zero, Nat.mul_comm] at hsource
    exact hsource
  by_cases hχ : χ = 1
  · have : IsEmpty {J : I // P J} := ⟨fun J => J.property (by simp [P, hχ])⟩
    exact ⟨D, inferInstance, hcentral (by rw [Nat.card_of_isEmpty, mul_zero])⟩
  let χr := χ.rangeRestrict
  let : Nontrivial χ.range := by
    by_contra! h
    apply hχ
    apply MonoidHom.ext
    intro g
    exact congrArg Subtype.val (Subsingleton.elim (χr g) 1)
  have hker (J : Subgroup G) : J ≤ χr.ker ↔ χ.comp J.subtype = 1 := by
    constructor
    · intro h
      apply MonoidHom.ext
      intro g
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp (h g.property))
    · intro h g hg
      exact MonoidHom.mem_ker.mpr (Subtype.ext (DFunLike.congr_fun h (⟨g, hg⟩ : J)))
  have hmarks : Nat.card {J : I // P J} = Nat.card {J : I // ¬ J.val ≤ χr.ker} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun J => not_congr (hker J.val).symm))
  rw [hmarks] at hsource
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  exact split_prime_power_total_comparison_of_full_codimension_weights_and_marked_character hG hc Y ρ L hL hi
    ψ hψ χr χ.rangeRestrict_surjective ((hker Y).mpr hY) hsource

/-- For a diagonal four-space with trivial bottom action, one scalar
character realizes the total projection count at the exact index. -/
theorem split_prime_power_total_comparison_four_of_invariant_diagonal_trivial_bottom
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hm : orderOf (p : ZMod q) = 1)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (Fin 4 → ZMod p)) (χ : Fin 4 → G →* (ZMod p)ˣ)
    (he : ∀ g v k, e (quotientModuleAction ρ L hL g v) k = (χ k g : ZMod p) * e v k)
    (h₀ : (quotientModuleAction ρ L hL).comp Y.subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let hLg := fun g (_ : g ∈ Y) => hL g
  let B := splitCoordinateSubgroup Y ρ L hLg
  let I := {J : Subgroup G // Y ≤ J}
  let Z := {K : Subgroup E // B ≤ K}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype I := Fintype.ofFinite _
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  let C := Nat.card (Submodule F Q)
  let R := ∑ D : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F D)
  let P (k : Fin 4) (J : I) := (χ k).comp J.val.subtype ≠ 1
  let f (K : Z) : I := ⟨K.val.map SemidirectProduct.rightHom, (splitIntervalCoordinates Y ρ L hLg K).property.1⟩
  let w (J : I) := Nat.card {K : Z // f K = J}
  have hd : Module.finrank F Q = 4 := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hb (J : I) : 4 * w J ≤ 4 * C + (R - C) * Nat.card {k : Fin 4 // P k J} := by
    let J' := J.val
    let : Fintype (⊤ : Subgroup J') := Fintype.ofFinite _
    let M := invariantSpan (ρ.comp J'.subtype) L
    let τ := saturatedProjectionAction ρ L J'
    let W := (subgroup_average (⊤ : Subgroup J') τ).ker
    let A := linear_fixed_submodule (⊤ : Subgroup J') τ
    let : Finite (V ⧸ M) := Finite.of_surjective M.mkQ M.mkQ_surjective
    have hr := pgroup_subgroup_card_cast_ne_zero (hG.to_subgroup J') hc (⊤ : Subgroup J')
    have hdim := Submodule.finrank_add_eq_of_isCompl (isCompl_fixed_averaging_kernel ⊤ τ hr)
    change Module.finrank F A + Module.finrank F W = Module.finrank F (V ⧸ M) at hdim
    have hM : M = L := le_antisymm (invariantSpan_le (ρ.comp J'.subtype) le_rfl (fun g => hL g.val))
      (le_invariantSpan (ρ.comp J'.subtype) L)
    rw [hM, hd] at hdim
    have hA := (finrank_fixed_saturated_eq_of_invariant ρ L hL J').trans
      (finrank_fixed_submodule_of_diagonal_action β J' e χ he)
    change Module.finrank F A = Nat.card {k : Fin 4 // (χ k).comp J'.subtype = 1} at hA
    have hpart : Nat.card {k : Fin 4 // (χ k).comp J'.subtype = 1} +
        Nat.card {k : Fin 4 // P k J} = 4 := by
      let g (k : Fin 4) := (χ k).comp J'.subtype = 1
      change Nat.card {k : Fin 4 // g k} + Nat.card {k : Fin 4 // ¬ g k} = 4
      let : Fintype {k : Fin 4 // g k} := Fintype.ofFinite _
      let : Fintype {k : Fin 4 // ¬ g k} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card (α := {k : Fin 4 // g k}),
        Nat.card_eq_fintype_card (α := {k : Fin 4 // ¬ g k}), Fintype.card_subtype_compl,
        Fintype.card_fin]
      have hle := Fintype.card_subtype_le g
      rw [Fintype.card_fin] at hle
      omega
    have hW : Module.finrank F W = Nat.card {k : Fin 4 // P k J} := by omega
    let fi : {K : Z // f K = J} ≃ {K : Z // K.val.map SemidirectProduct.rightHom = J.val} :=
      Equiv.subtypeEquivRight (fun K => ⟨fun h => congrArg Subtype.val h,
        fun h => Subtype.ext (show (f K).val = J.val from h)⟩)
    change 4 * Nat.card {K : Z // f K = J} ≤ _
    rw [Nat.card_congr fi]
    have hf := split_projection_fiber_scaled_by_moving_rank_in_four hp hG hc Y ρ L hLg hi hd hm J'
    change _ ≤ 4 * C + (R - C) * Module.finrank F W at hf
    exact hf.trans_eq (by rw [hW])
  obtain ⟨k, hk⟩ := exists_mark_bounding_four_weight_sum P w C (R - C) hb
  have hc' : (χ k).comp Y.subtype = 1 := by
    apply MonoidHom.ext
    intro g
    let x : Fin 4 → F := Pi.single k 1
    let v := e.symm x
    have hv : β g.val v = v := DFunLike.congr_fun (DFunLike.congr_fun h₀ g) v
    have hh := he g.val v k
    rw [show quotientModuleAction ρ L hL g.val v = v from hv, show e v = x from e.apply_symm_apply x] at hh
    simp [x] at hh
    exact Units.ext hh.symm
  apply split_prime_power_total_comparison_of_full_codimension_weights_of_cyclic_mark
    hG hc Y ρ L hLg hi hm (χ k) hc'
  change Nat.card Z ≤ C * Nat.card I + (R - C) * Nat.card {J : I // P k J}
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  exact hk

/-- All relative four-spaces at order one admit the exact-index comparison
when the projected prime is greater than three. -/
theorem split_prime_power_total_comparison_four_of_order_one_of_projected_prime_gt_three
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod q) = 1)
    (hq : 3 < q) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let F := ZMod p
  let Q := V ⧸ L
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  by_cases hs : linearSubspaceStabilizer ρ L = ⊤
  swap
  · exact split_prime_power_total_comparison_four_of_one_dimensional_blocks_of_proper_stabilizer hG hc Y ρ L hL hi hd hm hs
  have hL' (g : G) : ∀ v ∈ L, ρ g v ∈ L :=
    (show g ∈ linearSubspaceStabilizer ρ L from hs ▸ Subgroup.mem_top g).1
  let β := quotientModuleAction ρ L hL'
  let A := linear_fixed_submodule Y β
  have hp : 3 ≤ p := by
    have hdiv : q ∣ p - 1 := by
      simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
        (hm ▸ dvd_rfl)
    have hle := Nat.le_of_dvd (by have := (Fact.out : p.Prime).one_lt; omega) hdiv
    omega
  have hA := Submodule.finrank_le (R := F) A
  change Module.finrank F Q = 4 at hd
  rw [hd] at hA
  have hcases : Module.finrank F A ≤ 1 ∨ Module.finrank F A = 2 ∨
      Module.finrank F A = 3 ∨ Module.finrank F A = 4 := by omega
  rcases hcases with h | h | h | h
  · exact ⟨_, inferInstance, split_prime_power_total_comparison_of_invariant_fixed_rank_le_one
      hG hc Y ρ L hL' hi ((by decide : 3 ≤ 4).trans hd.ge) h⟩
  · exact ⟨_, inferInstance, split_prime_power_total_comparison_four_of_invariant_fixed_rank_two
      hp hG hc Y ρ L hL' hi hd h⟩
  · exact split_prime_power_total_comparison_four_of_invariant_fixed_rank_three hG hc Y ρ L hL' hi hd hm h
  · have htop : A = ⊤ := Submodule.eq_top_of_finrank_eq (h.trans hd.symm)
    have h₀ : β.comp Y.subtype = 1 := by
      apply MonoidHom.ext
      intro g
      apply LinearEquiv.ext
      intro v
      have hv : v ∈ A := htop ▸ Submodule.mem_top
      exact hv g.val g.property
    have hq' : 4 < q := by
      have hne : q ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ (Fact.out : q.Prime))
      omega
    obtain ⟨e, χ, he⟩ := exists_scalar_characters_of_order_one_of_dimension_lt_prime hG hc hd hm hq' β
    exact split_prime_power_total_comparison_four_of_invariant_diagonal_trivial_bottom
      hp hG hc Y ρ L hL' hi hm e χ he h₀

/-- The order-one four-space comparison at projected primes above three
lifts through a transitive Sylow restriction. -/
theorem coprime_prime_power_total_comparison_four_of_order_one_of_projected_prime_gt_three
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hm : orderOf (p : ZMod q) = 1) (hq : 3 < q) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let P : Sylow q G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = q ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_four_of_order_one_of_projected_prime_gt_three
      P.isPGroup' hc Y ρ L hL hy hd hm hq
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- A rank-one invariant subspace lies in one eigenspace. -/
theorem exists_eigenspace_containing_invariant_line {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (T : Module.End F V) (D : Submodule F V)
    (hd : Module.finrank F D = 1) (hD : ∀ v ∈ D, T v ∈ D) :
    ∃ c : F, T.HasEigenvalue c ∧ D ≤ T.eigenspace c := by
  let : Nontrivial D := Module.nontrivial_of_finrank_pos (by rw [hd]; decide)
  obtain ⟨v, hv⟩ := exists_ne (0 : D)
  have hv' : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  have hs := eq_span_singleton_of_mem_of_finrank_eq_one hd v.property hv'
  have ht : T v.val ∈ F ∙ v.val := hs ▸ hD v.val v.property
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ht
  have he : T.HasEigenvector c v.val := ⟨Module.End.mem_eigenspace_iff.mpr hc.symm, hv'⟩
  refine ⟨c, T.hasEigenvalue_of_hasEigenvector he, ?_⟩
  rw [hs, Submodule.span_le]
  exact Set.singleton_subset_iff.mpr (Module.End.mem_eigenspace_iff.mpr hc.symm)

/-- In a four-space, eigenspaces of rank at most two confine all invariant lines
to at most four families, each with at most p plus three subspaces. -/
theorem card_invariant_lines_le_of_small_eigenspaces_four {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (T : Module.End (ZMod p) V) (hd : Module.finrank (ZMod p) V = 4)
    (he : ∀ c, Module.finrank (ZMod p) (T.eigenspace c) ≤ 2) :
    Nat.card {D : Submodule (ZMod p) V // Module.finrank (ZMod p) D = 1 ∧ ∀ v ∈ D, T v ∈ D} ≤
      4 * (p + 3) := by
  classical
  let F := ZMod p
  let I := {D : Submodule F V // Module.finrank F D = 1 ∧ ∀ v ∈ D, T v ∈ D}
  let E := {c : F // T.HasEigenvalue c}
  let : Fintype E := Fintype.ofFinite _
  choose v hv using fun c : E => c.property.exists_hasEigenvector
  have hv' := T.eigenvectors_linearIndependent' (fun c : E => c.val) Subtype.val_injective v hv
  have hE := hv'.fintype_card_le_finrank
  rw [hd, ← Nat.card_eq_fintype_card] at hE
  choose c hc hD using fun D : I =>
    exists_eigenspace_containing_invariant_line T D.val D.property.1 D.property.2
  let f (D : I) : Σ c : E, Submodule F (T.eigenspace c.val) :=
    ⟨⟨c D, hc D⟩, D.val.comap (T.eigenspace (c D)).subtype⟩
  let val (z : Σ c : E, Submodule F (T.eigenspace c.val)) : Submodule F V :=
    z.2.map (T.eigenspace z.1.val).subtype
  have hf : Function.Injective f := by
    intro x y hh
    have H := congrArg val hh
    change (x.val.comap (T.eigenspace (c x)).subtype).map (T.eigenspace (c x)).subtype =
      (y.val.comap (T.eigenspace (c y)).subtype).map (T.eigenspace (c y)).subtype at H
    rw [Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype,
      Submodule.range_subtype, inf_eq_right.mpr (hD x), inf_eq_right.mpr (hD y)] at H
    exact Subtype.ext H
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : E, (p + 3) := Finset.sum_le_sum (fun c _ =>
      card_submodule_le_prime_add_three_of_finrank_le_two (he c.val))
    _ = Nat.card E * (p + 3) := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hE

/-- A coprime invariant plane containing an invariant line is spanned by
two invariant lines. -/
theorem invariant_plane_eq_sup_of_invariant_lines {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (ρ : G →* V ≃ₗ[ZMod p] V)
    (D U : Submodule (ZMod p) V) (hle : U ≤ D)
    (hd : Module.finrank (ZMod p) D = 2) (hu : Module.finrank (ZMod p) U = 1)
    (hD : ∀ g, ∀ v ∈ D, ρ g v ∈ D) (hU : ∀ g, ∀ v ∈ U, ρ g v ∈ U) :
    ∃ W : Submodule (ZMod p) V, Module.finrank (ZMod p) W = 1 ∧
      (∀ g, ∀ v ∈ W, ρ g v ∈ W) ∧ D = U ⊔ W := by
  let F := ZMod p
  let σ := restrictLinearAction ρ D hD
  let U' := U.comap D.subtype
  have hU' (g : G) : ∀ v ∈ U', σ g v ∈ U' := fun v hv => hU g v.val hv
  obtain ⟨W', hUW, hW'⟩ := exists_invariant_complement_of_coprime_action hG hc σ U' hU'
  let W := W'.map D.subtype
  have hdim := Submodule.finrank_add_eq_of_isCompl hUW
  have hUdim : Module.finrank F U' = 1 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq.trans hu
  change Module.finrank F U' + Module.finrank F W' = Module.finrank F D at hdim
  change Module.finrank F D = 2 at hd
  have hw : Module.finrank F W' = 1 := by omega
  have hWdim : Module.finrank F W = 1 := by
    change Module.finrank F (W'.map D.subtype) = 1
    exact (Submodule.equivMapOfInjective D.subtype D.subtype_injective W').finrank_eq.symm.trans hw
  refine ⟨W, hWdim, ?_, ?_⟩
  · intro g v hv
    obtain ⟨w, hw', rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_map.mpr ⟨σ g w, hW' g w hw', rfl⟩
  · have hh := congrArg (fun S : Submodule F D => S.map D.subtype) hUW.sup_eq_top
    rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype] at hh
    change (U.comap D.subtype).map D.subtype ⊔ W = D at hh
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle] at hh
    exact hh.symm

/-- A coprime four-space has at most the square of its invariant-line count,
plus p squared plus one, invariant planes. -/
theorem card_invariant_planes_le_of_invariant_line_count_four {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (ρ : G →* V ≃ₗ[ZMod p] V)
    (hd : Module.finrank (ZMod p) V = 4) :
    let F := ZMod p
    let stable (D : Submodule F V) := ∀ g, ∀ v ∈ D, ρ g v ∈ D
    let I := {D : Submodule F V // Module.finrank F D = 1 ∧ stable D}
    let P := {D : Submodule F V // Module.finrank F D = 2 ∧ stable D}
    Nat.card P ≤ (Nat.card I) ^ 2 + (p ^ 2 + 1) := by
  classical
  let F := ZMod p
  let stable (D : Submodule F V) := ∀ g, ∀ v ∈ D, ρ g v ∈ D
  let I := {D : Submodule F V // Module.finrank F D = 1 ∧ stable D}
  let P := {D : Submodule F V // Module.finrank F D = 2 ∧ stable D}
  let R := {D : P // ¬ ∃ U : I, U.val ≤ D.val}
  let S := {D : P // ∃ U : I, U.val ≤ D.val}
  have hdecomp (D : S) : ∃ U W : I, D.val.val = U.val ⊔ W.val := by
    obtain ⟨U, hU⟩ := D.property
    obtain ⟨W, hW, hWi, hD⟩ := invariant_plane_eq_sup_of_invariant_lines
      hG hc ρ D.val.val U.val hU D.val.property.1 U.property.1 D.val.property.2 U.property.2
    exact ⟨U, ⟨W, hW, hWi⟩, hD⟩
  choose U W hD using hdecomp
  have hS : Nat.card S ≤ (Nat.card I) ^ 2 := by
    let f (D : S) := (U D, W D)
    have hf : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      apply Subtype.ext
      exact (hD x).trans ((congrArg (fun z : I × I => z.1.val ⊔ z.2.val) he).trans (hD y).symm)
    exact (Nat.card_le_card_of_injective f hf).trans_eq (by rw [Nat.card_prod, pow_two])
  have hdis (x y : R) (hne : x ≠ y) : Disjoint x.val.val y.val.val := by
    rw [disjoint_iff]
    by_contra hn
    let D := x.val.val ⊓ y.val.val
    have hpos : 0 < Module.finrank F D :=
      Nat.pos_of_ne_zero (fun hz => hn (Submodule.finrank_eq_zero.mp hz))
    have hx : D < x.val.val := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro he
      have hxy : x.val.val ≤ y.val.val := he ▸ inf_le_right
      exact hne (Subtype.ext (Subtype.ext
        (Submodule.eq_of_le_of_finrank_le hxy (y.val.property.1.trans x.val.property.1.symm).le)))
    have hh := Submodule.finrank_lt_finrank_of_lt hx
    rw [x.val.property.1] at hh
    have hrank : Module.finrank F D = 1 := by omega
    have hstable : stable D := fun g v hv =>
      ⟨x.val.property.2 g v hv.1, y.val.property.2 g v hv.2⟩
    exact x.property ⟨⟨D, hrank, hstable⟩, inf_le_left⟩
  have hR := card_mul_sub_one_le_of_disjoint_submodules (⊤ : Submodule F V)
    (fun z : R => z.val.val) (fun _ => le_top) (fun z => z.val.property.1) hdis
  rw [finrank_top, hd] at hR
  have hprod : p ^ 4 - 1 = (p ^ 2 + 1) * (p ^ 2 - 1) := by
    rw [Nat.mul_sub_left_distrib, add_mul, one_mul, mul_one]
    rw [← pow_add]
    change p ^ 4 - 1 = p ^ 4 + p ^ 2 - (p ^ 2 + 1)
    omega
  have hp₂ : 2 ≤ p ^ 2 := (Fact.out : p.Prime).two_le.trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by decide : 1 ≤ 2))
  have hR' : Nat.card R ≤ p ^ 2 + 1 :=
    Nat.le_of_mul_le_mul_right (hR.trans_eq hprod) (by omega)
  let e : P ≃ S ⊕ R := (Equiv.sumCompl (fun D : P => ∃ U : I, U.val ≤ D.val)).symm
  change Nat.card P ≤ _
  rw [Nat.card_congr e, Nat.card_sum]
  exact Nat.add_le_add hS hR'

/-- The rank-by-rank outside-projection bound fits half of the two graph contributions
to the full scalar four-space weight in characteristic at least seven. -/
theorem four_space_outside_projection_weight_le_sixth_power {p : ℕ} (hp : 7 ≤ p) :
    p ^ 4 + 4 * (p + 3) * p ^ 3 +
      ((4 * (p + 3)) ^ 2 + (p ^ 2 + 1)) * p ^ 2 + 2 * p ^ 3 * p + 1 ≤ p ^ 6 := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
  nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 4),
    Nat.zero_le (x ^ 5), Nat.zero_le (x ^ 6)]

/-- A four-space has at most twice the field cube many hyperplanes. -/
theorem card_hyperplanes_le_twice_cube_of_finrank_four {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = 4) :
    Nat.card {D : Submodule (ZMod p) V // Module.finrank (ZMod p) D = 3} ≤ 2 * p ^ 3 := by
  let F := ZMod p
  let U := Module.Dual F V
  let : Finite U := Finite.of_injective (fun t : U => (t : V → F)) DFunLike.coe_injective
  let I := {D : Submodule F V // Module.finrank F D = 3}
  let J := {D : Submodule F U // Module.finrank F D = 1}
  have hU : Module.finrank F U = 4 := (Subspace.dual_finrank_eq (K := F) (V := V)).trans hd
  let f (D : I) : J := ⟨D.val.dualAnnihilator, by
    have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq D.val
    change Module.finrank F D.val + Module.finrank F D.val.dualAnnihilator = Module.finrank F V at hh
    change Module.finrank F D.val.dualAnnihilator = 1
    rw [D.property, hd] at hh
    omega⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (Subspace.dualAnnihilator_inj.mp (congrArg Subtype.val h))
  have hs := card_mul_sub_one_le_of_disjoint_submodules (⊤ : Submodule F U)
    (fun z : J => z.val) (fun _ => le_top) (fun x => x.property) (fun x y h => by
      rw [disjoint_iff]
      by_contra hn
      have hpos : 0 < Module.finrank F (x.val ⊓ y.val : Submodule F U) :=
        Nat.pos_iff_ne_zero.mpr (fun hz => hn (Submodule.finrank_eq_zero.mp hz))
      have hx := Submodule.eq_of_le_of_finrank_le (inf_le_left : x.val ⊓ y.val ≤ x.val)
        (by rw [x.property]; exact hpos)
      have hy := Submodule.eq_of_le_of_finrank_le (inf_le_right : x.val ⊓ y.val ≤ y.val)
        (by rw [y.property]; exact hpos)
      exact h (Subtype.ext (hx.symm.trans hy)))
  rw [finrank_top, hU, pow_one] at hs
  have hp := (Fact.out : p.Prime).two_le
  have hm : p ^ 4 - 1 ≤ (2 * p ^ 3) * (p - 1) := by
    have hpos : 0 < p ^ 4 := pow_pos (Fact.out : p.Prime).pos _
    have hp₁ : 1 ≤ p := by omega
    have hp₄ : 1 ≤ p ^ 4 := hpos
    zify [hp₁, hp₄]
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hp
    have he : (p : ℤ) = 2 + x := by exact_mod_cast hx
    rw [he]
    nlinarith [pow_nonneg (show (0 : ℤ) ≤ x by positivity) 2,
      pow_nonneg (show (0 : ℤ) ≤ x by positivity) 3,
      pow_nonneg (show (0 : ℤ) ≤ x by positivity) 4]
  exact (Nat.card_le_card_of_injective f hf).trans
    (Nat.le_of_mul_le_mul_right (hs.trans hm) (by omega))

/-- Graphs in ranks one and two of a four-space contribute at least
two field sixth powers to the full scalar weight. -/
theorem twice_sixth_power_le_four_space_codimension_weights {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    [Fintype (Submodule (ZMod p) V)] (hd : Module.finrank (ZMod p) V = 4) :
    2 * p ^ 6 ≤ ∑ D : Submodule (ZMod p) V, p ^ (4 - Module.finrank (ZMod p) D) := by
  classical
  let F := ZMod p
  let I := Submodule F V
  change Module.finrank F V = 4 at hd
  have h₁ := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := 1)
    (show 1 ≤ Module.finrank F V by omega)
  have h₂ := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := 2)
    (show 2 ≤ Module.finrank F V by omega)
  rw [hd] at h₁ h₂
  change p ^ 3 ≤ Nat.card {D : I // Module.finrank F D = 1} at h₁
  change p ^ 4 ≤ Nat.card {D : I // Module.finrank F D = 2} at h₂
  have hw (D : I) : (if Module.finrank F D = 1 then p ^ 3 else 0) +
      (if Module.finrank F D = 2 then p ^ 2 else 0) ≤ p ^ (4 - Module.finrank F D) := by
    by_cases h : Module.finrank F D = 1
    · simp [h]
    by_cases h' : Module.finrank F D = 2
    · simp [h']
    · simp [h, h']
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun D _ => hw D)
  rw [Finset.sum_add_distrib] at hs
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, Nat.cast_id] at hs
  have hm := Nat.add_le_add (Nat.mul_le_mul_right (p ^ 3) h₁) (Nat.mul_le_mul_right (p ^ 2) h₂)
  rw [← pow_add, ← pow_add] at hm
  change p ^ 6 + p ^ 6 ≤ _ at hm
  rw [two_mul]
  exact hm.trans hs

/-- If one element has eigenspaces of rank at most two, the invariant
subspaces of a coprime four-space carry at most the sixth-power weight. -/
theorem sum_invariant_codimension_weights_le_of_small_eigenspaces_four
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hp : 7 ≤ p) (hG : IsPGroup q G) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (hd : Module.finrank (ZMod p) V = 4) (g : G)
    (he : ∀ c, Module.finrank (ZMod p) (Module.End.eigenspace (ρ g).toLinearMap c) ≤ 2) :
    let F := ZMod p
    let I := {D : Submodule F V // ∀ g, ∀ v ∈ D, ρ g v ∈ D}
    let _ : Fintype I := Fintype.ofFinite _
    (∑ D : I, p ^ (4 - Module.finrank F D.val)) ≤ p ^ 6 := by
  classical
  let F := ZMod p
  let stable (D : Submodule F V) := ∀ g, ∀ v ∈ D, ρ g v ∈ D
  let I := {D : Submodule F V // stable D}
  let : Fintype I := Fintype.ofFinite _
  let rk (D : I) : Fin 5 := ⟨Module.finrank F D.val, by
    have hh := Submodule.finrank_le (R := F) D.val
    change Module.finrank F V = 4 at hd
    omega⟩
  let R (k : ℕ) := {D : Submodule F V // Module.finrank F D = k ∧ stable D}
  have hline : Nat.card (R 1) ≤ 4 * (p + 3) := by
    let c (D : R 1) : {D : Submodule F V // Module.finrank F D = 1 ∧ ∀ v ∈ D, (ρ g).toLinearMap v ∈ D} :=
      ⟨D.val, D.property.1, D.property.2 g⟩
    exact (Nat.card_le_card_of_injective c (fun _ _ h => Subtype.ext (congrArg (fun D : {D : Submodule F V // Module.finrank F D = 1 ∧ ∀ v ∈ D, (ρ g).toLinearMap v ∈ D} => D.val) h))).trans
      (card_invariant_lines_le_of_small_eigenspaces_four (ρ g).toLinearMap hd he)
  have hplane : Nat.card (R 2) ≤ (4 * (p + 3)) ^ 2 + (p ^ 2 + 1) :=
    (card_invariant_planes_le_of_invariant_line_count_four hG hc ρ hd).trans
      (Nat.add_le_add_right ((Nat.pow_le_pow_left hline) 2) _)
  have hhyper : Nat.card (R 3) ≤ 2 * p ^ 3 := by
    let c (D : R 3) : {D : Submodule F V // Module.finrank F D = 3} := ⟨D.val, D.property.1⟩
    exact (Nat.card_le_card_of_injective c (fun _ _ h => Subtype.ext (congrArg (fun D : {D : Submodule F V // Module.finrank F D = 3} => D.val) h))).trans
      (card_hyperplanes_le_twice_cube_of_finrank_four hd)
  have hz : Nat.card (R 0) ≤ 1 := by
    let : Subsingleton (R 0) := ⟨fun x y => Subtype.ext
      ((Submodule.finrank_eq_zero.mp x.property.1).trans (Submodule.finrank_eq_zero.mp y.property.1).symm)⟩
    exact (Nat.card_le_card_of_injective (fun _ : R 0 => ()) (fun _ _ _ => Subsingleton.elim _ _)).trans_eq Nat.card_unique
  have ht : Nat.card (R 4) ≤ 1 := by
    let : Subsingleton (R 4) := ⟨fun x y => Subtype.ext
      ((Submodule.eq_top_of_finrank_eq (x.property.1.trans hd.symm)).trans
        (Submodule.eq_top_of_finrank_eq (y.property.1.trans hd.symm)).symm)⟩
    exact (Nat.card_le_card_of_injective (fun _ : R 4 => ()) (fun _ _ _ => Subsingleton.elim _ _)).trans_eq Nat.card_unique
  have hsum : (∑ D : I, p ^ (4 - Module.finrank F D.val)) =
      ∑ k : Fin 5, Nat.card (R k.val) * p ^ (4 - k.val) := by
    let S (k : Fin 5) := {D : I // rk D = k}
    let : ∀ k, Fintype (S k) := fun _ => Fintype.ofFinite _
    let c (k : Fin 5) : S k ≃ R k.val :=
      { toFun := fun D => ⟨D.val.val, congrArg Fin.val D.property, D.val.property⟩
        invFun := fun D => ⟨⟨D.val, D.property.2⟩, Fin.ext D.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv rk) (fun D : I => p ^ (4 - Module.finrank F D.val)),
      Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro k _
    have heq (D : S k) : Module.finrank F D.val.val = k.val := congrArg Fin.val D.property
    change (∑ D : S k, p ^ (4 - Module.finrank F D.val.val)) = _
    simp only [heq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.cast_id, Nat.card_congr (c k)]
  dsimp only
  rw [hsum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  change Nat.card (R 0) * p ^ 4 + (Nat.card (R 1) * p ^ 3 +
    (Nat.card (R 2) * p ^ 2 + (Nat.card (R 3) * p ^ 1 + (Nat.card (R 4) * p ^ 0 + 0)))) ≤ _
  rw [pow_one, pow_zero, mul_one, add_zero]
  have hsum' := Nat.add_le_add (Nat.mul_le_mul_right (p ^ 4) hz)
    (Nat.add_le_add (Nat.mul_le_mul_right (p ^ 3) hline)
      (Nat.add_le_add (Nat.mul_le_mul_right (p ^ 2) hplane)
        (Nat.add_le_add (Nat.mul_le_mul_right p hhyper) ht)))
  exact hsum'.trans (by simpa only [one_mul, ← Nat.add_assoc] using four_space_outside_projection_weight_le_sixth_power hp)

/-- A ternary projection moving the monomial coordinates fits the sixth-power weight. -/
theorem split_projection_fiber_le_of_nondiagonal_four_coordinate_ternary_projection
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hp : 7 ≤ p) (hG : IsPGroup 3 G) (hc : p.Coprime 3) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 3 ^ a) (J : Subgroup G)
    (e : (V ⧸ L) ≃ₗ[ZMod p] (Fin 4 → ZMod p))
    (mρ : G →* ((Fin 4 → (ZMod p)ˣ) ⋊[coordinatePermutationAction (Fin 4) (ZMod p)ˣ]
      Equiv.Perm (Fin 4)))
    (he : ∀ g v k, e (quotientModuleAction ρ L hL g v) k =
      ((mρ g).left k : ZMod p) * e v ((mρ g).right.symm k))
    (hJ : ¬ J ≤ (SemidirectProduct.rightHom.comp mρ).ker) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤ p ^ 6 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let σ := β.comp J.subtype
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let I := {D : Submodule F Q // ∀ g, ∀ v ∈ D, σ g v ∈ D}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype T := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  have hd : Module.finrank F Q = 4 := by rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hj : ∃ g ∈ J, (mρ g).right ≠ 1 := by
    by_contra hn
    push Not at hn
    exact hJ (fun j hj => MonoidHom.mem_ker.mpr (hn j hj))
  obtain ⟨g, hg, hπ⟩ := hj
  have heig (c : F) : Module.finrank F (Module.End.eigenspace (σ ⟨g, hg⟩).toLinearMap c) ≤ 2 := by
    have h := finrank_eigenspace_le_two_of_four_coordinate_ternary_cycle hG β g c e mρ he hπ
    have heq : (Module.End.eigenspace (σ ⟨g, hg⟩).toLinearMap c) = ((β g).toLinearMap - c • LinearMap.id).ker := by
      ext v
      rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
      change β g v = c • v ↔ β g v - c • v = 0
      exact sub_eq_zero.symm
    rwa [heq]
  obtain ⟨f, hf, hw⟩ := exists_weighted_coefficient_coordinate_embedding Y ρ L J
  have hstable (z : T) : ∀ g, ∀ v ∈ f z, σ g v ∈ f z := by
    intro g v hv
    rw [(hw z).1] at hv ⊢
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_map.mpr ⟨ρ g.val u, z.val.property.2.2 g.val (z.property.symm ▸ g.property) u hu, rfl⟩
  let t (z : T) : I := ⟨f z, hstable z⟩
  have ht : Function.Injective t := fun _ _ h => hf (congrArg Subtype.val h)
  let weight (D : I) := p ^ (4 - Module.finrank F D.val)
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
  calc
    _ ≤ ∑ z : T, weight (t z) := Finset.sum_le_sum (fun z _ => by
      have hh := (hw z).2
      change _ ≤ p ^ (Module.finrank F Q - Module.finrank F (f z)) at hh
      rwa [hd] at hh)
    _ = ∑ D ∈ Finset.univ.image t, weight D := by rw [Finset.sum_image ht.injOn]
    _ ≤ ∑ D : I, weight D := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := sum_invariant_codimension_weights_le_of_small_eigenspaces_four hp (hG.to_subgroup J) hc σ hd ⟨g, hg⟩ heig

/-- An index-three kernel allows an outside fiber bound up to half the scalar weight. -/
theorem split_prime_power_total_comparison_of_ternary_index_three_weight_gap
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p b : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hc : p.Coprime 3) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 3 ^ (b + 1))
    (hb : 1 ≤ b) (hm : orderOf (p : ZMod 3) = 1)
    [Fintype (Submodule (ZMod p) (V ⧸ L))]
    (N : ℕ) (S : Subgroup G) (hYS : Y ≤ S) (hS : S.index = 3)
    (hNR : 2 * N ≤ ∑ D : Submodule (ZMod p) (V ⧸ L),
      p ^ (Module.finrank (ZMod p) (V ⧸ L) - Module.finrank (ZMod p) D))
    (hout : ∀ J : Subgroup G, ¬ J ≤ S →
      let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
      Nat.card {U : {U : Subgroup E // B ≤ U} // U.val.map SemidirectProduct.rightHom = J} ≤ N) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := ZMod p
  let F₃ := ZMod 3
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let Z := {U : Subgroup E // B ≤ U}
  let I := {J : Subgroup G // Y ≤ J}
  let I₀ := {J : I // J.val ≤ S}
  let C := Nat.card (Submodule F Q)
  let R := ∑ D : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F D)
  let W := Fin b → F₃
  let W₁ := W × F₃
  let T := Multiplicative W₁
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  have hnR : 2 * N ≤ R := hNR
  have hCR : C ≤ R := by
    change Nat.card (Submodule F Q) ≤ _
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _ : Submodule F Q, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  have hsource : Nat.card Z ≤ N * Nat.card I + (R - N) * Nat.card I₀ := by
    apply split_interval_card_le_of_marked_projection_bounds Y ρ L (fun g _ => hL g) (fun J => J ≤ S)
    intro J
    dsimp only
    by_cases hJ : J ≤ S
    · rw [if_pos hJ]
      have hh := split_projection_fiber_le_of_full_codimension_weights hc Y ρ L (fun g _ => hL g) hi J
      exact hh.trans (by change R ≤ N + (R - N); omega)
    · rw [if_neg hJ, add_zero]
      exact hout J hJ
  have hSub (X : Type) [AddCommGroup X] [Module F₃ X] :
      Nat.card (Subgroup (Multiplicative X)) = Nat.card (Submodule F₃ X) :=
    Nat.card_congr (AddSubgroup.toSubgroup.toEquiv.symm.trans (AddSubgroup.toZModSubmodule 3).toEquiv)
  have hW : Module.finrank F₃ W = b := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hW₁ : Module.finrank F₃ W₁ = b + 1 := by rw [Module.finrank_prod, hW, Module.finrank_self]
  have hI : Nat.card I ≤ Nat.card (Submodule F₃ W₁) := by
    obtain ⟨z, _⟩ := prime_power_interval_rank_embedding Y hi
    let f : (Fin (b + 1) → F₃) ≃ₗ[F₃] W₁ := LinearEquiv.ofFinrankEq _ _
      (by rw [hW₁, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    exact (Finite.card_le_of_embedding z).trans_eq
      ((Nat.card_congr f.toAddEquiv.toMultiplicative.mapSubgroup.toEquiv).trans (hSub W₁))
  have hs : Y.relIndex S = 3 ^ b := by
    have hh := Subgroup.relIndex_mul_index hYS
    rw [hi, pow_succ, hS] at hh
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3) hh
  have hI₀ : Nat.card I₀ ≤ Nat.card (Submodule F₃ W) :=
    (card_projection_interval_inside_le_elementary Y S hs le_rfl).trans_eq (hSub W)
  have hM : 3 * Nat.card (Submodule F₃ W) ≤ Nat.card (Submodule F₃ W₁) := by
    let : Nontrivial W := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank F₃ W by rw [hW]; omega)
    let j (b : Bool) : Submodule F₃ W := if b then ⊤ else ⊥
    have hj : Function.Injective j := by
      intro x y h
      cases x <;> cases y <;> first | rfl | exact False.elim (bot_ne_top h) | exact False.elim (top_ne_bot h)
    have htwo := Nat.card_le_card_of_injective j hj
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at htwo
    have hg := card_submodule_prod_prime_field_growth (p := 3) (V := W)
    change 4 * Nat.card (Submodule F₃ W) + 1 ≤ Nat.card (Submodule F₃ W₁) + 3 at hg
    omega
  have hbound := (hsource.trans (Nat.add_le_add (Nat.mul_le_mul_left N hI) (Nat.mul_le_mul_left _ hI₀))).trans
    (three_space_weight_comparison_of_count_gap hnR hCR le_rfl hM)
  -- The marked model uses the final coordinate of the elementary binary projection.
  have hdiv : 3 ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := 3) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  let pr : T →* Multiplicative F₃ :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let χ := ψ.comp pr
  let α := (extensionFieldUnitAction F F Q).comp χ
  let D := Multiplicative Q ⋊[linearActionMulAut α] T
  have hT : Nat.card T = 3 ^ (b + 1) := by
    change Nat.card W₁ = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F₃), hW₁, ZMod.card]
  have hinactive := (card_inactive_last_coordinate_projections_le (A := W) ψ hψ).trans_eq (hSub W)
  have hsum : Nat.card {J : Subgroup T // χ.comp J.subtype = 1} +
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} = Nat.card (Subgroup T) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun J : Subgroup T => χ.comp J.subtype = 1))
  have hmark : Nat.card (Submodule F₃ W₁) - Nat.card (Submodule F₃ W) ≤
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} := by
    rw [hSub W₁] at hsum
    change Nat.card {J : Subgroup T // χ.comp J.subtype = 1} ≤ Nat.card (Submodule F₃ W) at hinactive
    omega
  have hmodel := scalar_model_card_ge_of_codimension_weights (V := Q) hc hT χ
  dsimp only at hmodel
  have hh := hbound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (R - C) hmark) _)
  rw [← hSub W₁] at hh
  refine ⟨D, inferInstance, ?_, hh.trans hmodel⟩
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hT,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, hi, htop, finrank_top]
  exact congrArg (· * 3 ^ (b + 1)) hQ

/-- A trivial bottom under an action with cyclic image can use that image as
the single mark for the full codimension weights. -/
theorem split_prime_power_total_comparison_of_trivial_bottom_and_cyclic_image
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hm : orderOf (p : ZMod q) = 1) (hY : (quotientModuleAction ρ L hL).comp Y.subtype = 1)
    [IsCyclic (quotientModuleAction ρ L hL).range] :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let χ := β.rangeRestrict
  let : Finite β.range := Finite.of_surjective χ β.rangeRestrict_surjective
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  let C := Nat.card (Submodule F Q)
  let R := ∑ D : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F D)
  have he (J : Subgroup G) : χ.comp J.subtype = 1 ↔ β.comp J.subtype = 1 := by
    constructor
    · intro h
      exact MonoidHom.ext fun j => congrArg Subtype.val (DFunLike.congr_fun h j)
    · intro h
      exact MonoidHom.ext fun j => Subtype.ext (DFunLike.congr_fun h j)
  have hCR : C ≤ R := by
    change Nat.card (Submodule F Q) ≤ _
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _ : Submodule F Q, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  apply split_prime_power_total_comparison_of_full_codimension_weights_of_cyclic_mark
    hG hc Y ρ L (fun g _ => hL g) hi hm χ ((he Y).mpr hY)
  apply split_interval_card_le_of_marked_projection_bounds Y ρ L (fun g _ => hL g)
    (fun J => χ.comp J.subtype ≠ 1) C (R - C)
  intro J
  dsimp only
  by_cases hJ : χ.comp J.subtype = 1
  · rw [if_neg (not_not.mpr hJ), add_zero]
    let : Fintype {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J} := Fintype.ofFinite _
    rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
    exact split_inactive_projection_coordinate_sum_le Y ρ L J
      ((saturatedProjectionAction_eq_one_iff_of_invariant ρ L hL J).mpr ((he J).mp hJ))
  · rw [if_pos hJ]
    have hb := split_projection_fiber_le_of_full_codimension_weights hc Y ρ L (fun g _ => hL g) hi J
    exact hb.trans (by change R ≤ C + (R - C); omega)

/-- Ternary four-spaces with invariant kernel intersection and trivial bottom
action admit the exact-index comparison. -/
theorem split_prime_power_total_comparison_four_of_invariant_ternary_trivial_bottom
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 3 G) (hc : p.Coprime 3) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 3 ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod 3) = 1)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  have hp : 7 ≤ p := by
    have hdiv : 3 ∣ p - 1 := by
      simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := 3) (i := 1)).mpr
        (hm ▸ dvd_rfl)
    obtain ⟨b, hb⟩ := hdiv
    have hp₂ := (Fact.out : p.Prime).two_le
    have hne : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ (Fact.out : p.Prime))
    omega
  have hYker : Y ≤ β.ker := fun y hy =>
    MonoidHom.mem_ker.mpr (DFunLike.congr_fun hY (⟨y, hy⟩ : Y))
  by_cases ha : a ≤ 1
  · have hdiv := Subgroup.index_dvd_of_le hYker
    rw [Subgroup.index_ker β, hi] at hdiv
    have hc₃ : Nat.card β.range ∣ 3 := hdiv.trans (by simpa only [pow_one] using Nat.pow_dvd_pow 3 ha)
    let : IsCyclic β.range := isCyclic_of_card_dvd_prime (p := 3) hc₃
    exact split_prime_power_total_comparison_of_trivial_bottom_and_cyclic_image hG hc Y ρ L hL hi hm hY
  obtain ⟨e, mρ, he⟩ := exists_monomial_form_of_four_dimensional_ternary_action hG hc hd hm β
  let π := SemidirectProduct.rightHom.comp mρ
  have hYS : Y ≤ π.ker := by
    intro g hg
    have h : β g = 1 := MonoidHom.mem_ker.mp (hYker hg)
    have hh : monomialLinearAction (Fin 4) F (mρ g) = monomialLinearAction (Fin 4) F 1 := by
      apply LinearEquiv.ext
      intro v
      obtain ⟨w, rfl⟩ := e.surjective v
      funext k
      have h' := (he g w k).symm
      change ((mρ g).left k : F) * e w ((mρ g).right.symm k) = e (β g w) k at h'
      rw [h] at h'
      rw [map_one]
      exact h'
    have h' := monomialLinearAction_injective (Fin 4) F hh
    exact MonoidHom.mem_ker.mpr (by change (mρ g).right = 1; rw [h']; rfl)
  rcases index_kernel_of_four_coordinate_permutation_action hG π with hπ | hπ
  · have htop : π.ker = ⊤ := Subgroup.index_eq_one.mp hπ
    -- On the kernel, the diagonal coordinates multiply componentwise.
    have hperm (g : G) : (mρ g).right = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g : g ∈ π.ker)
    let δ (k : Fin 4) : G →* Fˣ :=
      { toFun := fun g => (mρ g).left k
        map_one' := by rw [map_one]; rfl
        map_mul' := by
          intro g h
          rw [map_mul]
          change (mρ g).left k * (mρ h).left ((mρ g).right.symm k) = _
          rw [hperm]
          rfl }
    apply split_prime_power_total_comparison_four_of_invariant_diagonal_trivial_bottom
      (by omega) hG hc Y ρ L hL hi hm e δ ?_ hY
    intro g v i
    have hh := he g v i
    rw [hperm] at hh
    change e (β g v) i = ((mρ g).left i : F) * e v i at hh
    exact hh
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    have hweight := twice_sixth_power_le_four_space_codimension_weights (V := Q) hd
    have hweight' : 2 * p ^ 6 ≤ ∑ D : Submodule F Q,
        p ^ (Module.finrank F Q - Module.finrank F D) := by
      have hd' : Module.finrank F Q = 4 := hd
      rw [hd']
      exact hweight
    exact split_prime_power_total_comparison_of_ternary_index_three_weight_gap
      hc Y ρ L hL hi (by omega) hm (p ^ 6) π.ker hYS hπ hweight'
      (fun J => split_projection_fiber_le_of_nondiagonal_four_coordinate_ternary_projection hp hG hc Y ρ L hL hi J e mρ he)

/-- The order-one four-space comparison at projected prime three. -/
theorem split_prime_power_total_comparison_four_of_order_one_ternary
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 3 G) (hc : p.Coprime 3) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = 3 ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod 3) = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let F := ZMod p
  let Q := V ⧸ L
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  by_cases hs : linearSubspaceStabilizer ρ L = ⊤
  swap
  · exact split_prime_power_total_comparison_four_of_one_dimensional_blocks_of_proper_stabilizer hG hc Y ρ L hL hi hd hm hs
  have hL' (g : G) : ∀ v ∈ L, ρ g v ∈ L :=
    (show g ∈ linearSubspaceStabilizer ρ L from hs ▸ Subgroup.mem_top g).1
  let β := quotientModuleAction ρ L hL'
  let A := linear_fixed_submodule Y β
  have hp : 3 ≤ p := by
    have hdiv : 3 ∣ p - 1 := by
      simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := 3) (i := 1)).mpr
        (hm ▸ dvd_rfl)
    have hle := Nat.le_of_dvd (by have := (Fact.out : p.Prime).one_lt; omega) hdiv
    omega
  have hA := Submodule.finrank_le (R := F) A
  change Module.finrank F Q = 4 at hd
  rw [hd] at hA
  have hcases : Module.finrank F A ≤ 1 ∨ Module.finrank F A = 2 ∨
      Module.finrank F A = 3 ∨ Module.finrank F A = 4 := by omega
  rcases hcases with h | h | h | h
  · exact ⟨_, inferInstance, split_prime_power_total_comparison_of_invariant_fixed_rank_le_one
      hG hc Y ρ L hL' hi ((by decide : 3 ≤ 4).trans hd.ge) h⟩
  · exact ⟨_, inferInstance, split_prime_power_total_comparison_four_of_invariant_fixed_rank_two
      hp hG hc Y ρ L hL' hi hd h⟩
  · exact split_prime_power_total_comparison_four_of_invariant_fixed_rank_three hG hc Y ρ L hL' hi hd hm h
  · have htop : A = ⊤ := Submodule.eq_top_of_finrank_eq (h.trans hd.symm)
    have h₀ : β.comp Y.subtype = 1 := by
      apply MonoidHom.ext
      intro g
      apply LinearEquiv.ext
      intro v
      have hv : v ∈ A := htop ▸ Submodule.mem_top
      exact hv g.val g.property
    exact split_prime_power_total_comparison_four_of_invariant_ternary_trivial_bottom
      hG hc Y ρ L hL' hi hd hm h₀

/-- The ternary order-one four-space comparison
lifts through a transitive Sylow restriction. -/
theorem coprime_prime_power_total_comparison_four_of_order_one_ternary
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = 3 ^ a) (hc : p.Coprime 3)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hm : orderOf (p : ZMod 3) = 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = 3 ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_four_of_order_one_ternary
      P.isPGroup' hc Y ρ L hL hy hd hm
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- An eigenspace of a central element in a coprime action admits a
complement that splits every invariant subspace. -/
theorem exists_invariant_complement_splitting_at_central_eigenspace
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hG : IsPGroup q G) (hc : p.Coprime q) (ρ : G →* V ≃ₗ[ZMod p] V)
    (g : G) (hg : ∀ h : G, g * h = h * g) (c : ZMod p) :
    let A := Module.End.eigenspace (ρ g).toLinearMap c
    ∃ W : Submodule (ZMod p) V, IsCompl A W ∧
      (∀ h, ∀ v ∈ W, ρ h v ∈ W) ∧
      ∀ D : Submodule (ZMod p) V, (∀ h, ∀ v ∈ D, ρ h v ∈ D) →
        D = (D ⊓ A) ⊔ (D ⊓ W) := by
  let F := ZMod p
  let A := Module.End.eigenspace (ρ g).toLinearMap c
  let T := (ρ g).toLinearMap - c • LinearMap.id
  have hker : T.ker = A := by
    ext x
    rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
    change ρ g x - c • x = 0 ↔ ρ g x = c • x
    exact sub_eq_zero
  have hA (h : G) : ∀ v ∈ A, ρ h v ∈ A := by
    intro v hv
    apply Module.End.mem_eigenspace_iff.mpr
    change ρ g (ρ h v) = c • ρ h v
    have he : ρ g v = c • v := Module.End.mem_eigenspace_iff.mp hv
    rw [← LinearEquiv.mul_apply, ← map_mul, hg h, map_mul, LinearEquiv.mul_apply, he, map_smul]
  obtain ⟨W, hAW, hW⟩ := exists_invariant_complement_of_coprime_action hG hc ρ A hA
  have hrange (x : V) : T x ∈ W := by
    obtain ⟨⟨a, w⟩, rfl⟩ := (A.prodEquivOfIsCompl W hAW).surjective x
    have ha : T a.val = 0 := LinearMap.mem_ker.mp (hker.symm ▸ a.property)
    change T (a.val + w.val) ∈ W
    rw [map_add, ha, zero_add]
    exact W.sub_mem (hW g w.val w.property) (W.smul_mem c w.property)
  refine ⟨W, hAW, hW, ?_⟩
  intro D hD
  let σ := restrictLinearAction ρ D hD
  let P := A.comap D.subtype
  have hP (h : G) : ∀ v ∈ P, σ h v ∈ P := fun v hv => hA h v.val hv
  obtain ⟨C, hPC, hC⟩ := exists_invariant_complement_of_coprime_action hG hc σ P hP
  let T' : D →ₗ[F] D := (σ g).toLinearMap - c • LinearMap.id
  let R : C →ₗ[F] C :=
    (T'.comp C.subtype).codRestrict C (by
      intro v
      change (σ g v.val - c • v.val) ∈ C
      exact C.sub_mem (hC g v.val v.property) (C.smul_mem c v.property))
  have hR : Function.Injective R := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro v hv
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hz : T v.val.val = 0 := congrArg (fun z : C => z.val.val) (LinearMap.mem_ker.mp hv)
    have hAv : v.val.val ∈ A := hker ▸ (LinearMap.mem_ker.mpr hz : v.val.val ∈ T.ker)
    exact Submodule.disjoint_def.mp hPC.disjoint v.val hAv v.property
  have hRs : Function.Surjective R := LinearMap.injective_iff_surjective.mp hR
  have hCW : C.map D.subtype ≤ W := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨w, hw⟩ := hRs ⟨v, hv⟩
    have he : T w.val.val = v.val := congrArg (fun x : C => x.val.val) hw
    change v.val ∈ W
    exact he ▸ hrange w.val.val
  have hh := congrArg (fun U : Submodule F D => U.map D.subtype) hPC.sup_eq_top
  rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype] at hh
  change (A.comap D.subtype).map D.subtype ⊔ C.map D.subtype = D at hh
  rw [Submodule.map_comap_eq, Submodule.range_subtype] at hh
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  calc
    D = (D ⊓ A) ⊔ C.map D.subtype := hh.symm
    _ ≤ (D ⊓ A) ⊔ (D ⊓ W) :=
      sup_le le_sup_left ((le_inf (Submodule.map_subtype_le D C) hCW).trans le_sup_right)

/-- Group a codimension-weighted sum by the ranks of the subspaces. -/
theorem sum_submodule_codimension_weights_eq_rank_sum
    {V : Type*} [AddCommGroup V] [Finite V] {p d : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = d) (P : Submodule (ZMod p) V → Prop)
    [Fintype {D : Submodule (ZMod p) V // P D}] :
    (∑ D : {D : Submodule (ZMod p) V // P D}, p ^ (d - Module.finrank (ZMod p) D.val)) =
      ∑ k : Fin (d + 1), Nat.card {D : Submodule (ZMod p) V // Module.finrank (ZMod p) D = k.val ∧ P D} *
        p ^ (d - k.val) := by
  let F := ZMod p
  let I := {D : Submodule F V // P D}
  let rk (D : I) : Fin (d + 1) := ⟨Module.finrank F D.val, by
    have hh := Submodule.finrank_le (R := F) D.val
    change Module.finrank F V = d at hd
    omega⟩
  let R (k : ℕ) := {D : Submodule F V // Module.finrank F D = k ∧ P D}
  let S (k : Fin (d + 1)) := {D : I // rk D = k}
  let : ∀ k, Fintype (S k) := fun _ => Fintype.ofFinite _
  let c (k : Fin (d + 1)) : S k ≃ R k.val :=
    { toFun := fun D => ⟨D.val.val, congrArg Fin.val D.property, D.val.property⟩
      invFun := fun D => ⟨⟨D.val, D.property.2⟩, Fin.ext D.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv rk) (fun D : I => p ^ (d - Module.finrank F D.val)),
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  have heq (D : S k) : Module.finrank F D.val.val = k.val := congrArg Fin.val D.property
  change (∑ D : S k, p ^ (d - Module.finrank F D.val.val)) = Nat.card (R k.val) * p ^ (d - k.val)
  simp only [heq, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.cast_id, Nat.card_congr (c k)]

/-- The projective-plane line count. -/
theorem card_lines_of_finrank_three {V : Type*}
    [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hd : Module.finrank (ZMod p) V = 3) :
    Nat.card {D : Submodule (ZMod p) V // Module.finrank (ZMod p) D = 1} = p ^ 2 + p + 1 := by
  let F := ZMod p
  change Nat.card {D : Submodule F V // Module.finrank F D = 1} = _
  rw [← Nat.card_congr (Projectivization.equivSubmodule F V), Projectivization.card_of_finrank F V hd]
  rw [show Nat.card F = p from by rw [Nat.card_eq_fintype_card, ZMod.card]]
  simp [Finset.sum_range_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- A three-dimensional space has at most the scalar three-space weight
over all codimensions. -/
theorem sum_codimension_weights_le_of_finrank_three {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    [Fintype (Submodule (ZMod p) V)] (hd : Module.finrank (ZMod p) V = 3) :
    (∑ D : Submodule (ZMod p) V, p ^ (3 - Module.finrank (ZMod p) D)) ≤
      p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p) := by
  let F := ZMod p
  let R (k : ℕ) := {D : Submodule F V // Module.finrank F D = k ∧ True}
  let : Fintype {D : Submodule F V // True} := Fintype.ofFinite _
  have h₁ : Nat.card (R 1) ≤ p ^ 2 + p + 1 := by
    let f (z : R 1) : {D : Submodule F V // Module.finrank F D = 1} := ⟨z.val, z.property.1⟩
    exact (Nat.card_le_card_of_injective f
      (fun x y h => Subtype.ext (congrArg (fun z : {D : Submodule F V // Module.finrank F D = 1} => z.val) h))).trans_eq
      (card_lines_of_finrank_three hd)
  let W := Module.Dual F V
  let : Finite W := Finite.of_injective (fun t : W => (t : V → F)) DFunLike.coe_injective
  have hW : Module.finrank F W = 3 := (Subspace.dual_finrank_eq (K := F) (V := V)).trans hd
  let f (D : R 2) : {U : Submodule F W // Module.finrank F U = 1} :=
    ⟨D.val.dualAnnihilator, by
      have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq D.val
      change Module.finrank F D.val + Module.finrank F D.val.dualAnnihilator = Module.finrank F V at hh
      change Module.finrank F D.val.dualAnnihilator = 1
      rw [D.property.1, hd] at hh
      omega⟩
  have hf : Function.Injective f := fun _ _ he =>
    Subtype.ext (Subspace.dualAnnihilator_inj.mp (congrArg Subtype.val he))
  have h₂ : Nat.card (R 2) ≤ p ^ 2 + p + 1 :=
    (Nat.card_le_card_of_injective f hf).trans_eq (card_lines_of_finrank_three hW)
  have hz : Nat.card (R 0) ≤ 1 := by
    let : Subsingleton (R 0) := ⟨fun x y => Subtype.ext
      ((Submodule.finrank_eq_zero.mp x.property.1).trans (Submodule.finrank_eq_zero.mp y.property.1).symm)⟩
    exact (Nat.card_le_card_of_injective (fun _ : R 0 => ()) (fun _ _ _ => Subsingleton.elim _ _)).trans_eq Nat.card_unique
  have ht : Nat.card (R 3) ≤ 1 := by
    let : Subsingleton (R 3) := ⟨fun x y => Subtype.ext
      ((Submodule.eq_top_of_finrank_eq (x.property.1.trans hd.symm)).trans
        (Submodule.eq_top_of_finrank_eq (y.property.1.trans hd.symm)).symm)⟩
    exact (Nat.card_le_card_of_injective (fun _ : R 3 => ()) (fun _ _ _ => Subsingleton.elim _ _)).trans_eq Nat.card_unique
  have hs := sum_submodule_codimension_weights_eq_rank_sum hd (fun _ => True)
  rw [← Equiv.sum_comp (Equiv.subtypeUnivEquiv (fun _ : Submodule F V => True.intro))
    (fun D : Submodule F V => p ^ (3 - Module.finrank F D))]
  change (∑ D : {D : Submodule F V // True}, p ^ (3 - Module.finrank F D.val)) ≤ _
  rw [hs, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change Nat.card (R 0) * p ^ 3 + (Nat.card (R 1) * p ^ 2 + (Nat.card (R 2) * p ^ 1 +
    (Nat.card (R 3) * p ^ 0 + 0))) ≤ _
  rw [pow_one, pow_zero, mul_one, add_zero, Nat.mul_add]
  have h := Nat.add_le_add (Nat.mul_le_mul_right (p ^ 3) hz)
    (Nat.add_le_add (Nat.mul_le_mul_right (p ^ 2) h₁) (Nat.add_le_add (Nat.mul_le_mul_right p h₂) ht))
  rw [one_mul] at h
  omega

/-- For a line, the zero subspace and whole line have weights p and one. -/
theorem sum_codimension_weights_le_of_finrank_one {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    [Fintype (Submodule (ZMod p) V)] (hd : Module.finrank (ZMod p) V = 1) :
    (∑ D : Submodule (ZMod p) V, p ^ (1 - Module.finrank (ZMod p) D)) ≤ p + 1 := by
  classical
  let F := ZMod p
  let I := Submodule F V
  change Module.finrank F V = 1 at hd
  have hw (D : I) : p ^ (1 - Module.finrank F D) =
      (if D = ⊥ then p else 0) + (if D = ⊤ then 1 else 0) := by
    by_cases hz : D = ⊥
    · have ht : D ≠ ⊤ := by
        intro h
        have he := congrArg (fun U : I => Module.finrank F U) (hz.symm.trans h)
        rw [finrank_bot, finrank_top, hd] at he
        contradiction
      rw [if_pos hz, if_neg ht, add_zero, hz, finrank_bot, Nat.sub_zero, pow_one]
    have hpos : 0 < Module.finrank F D :=
      Nat.pos_of_ne_zero (fun he => hz (Submodule.finrank_eq_zero.mp he))
    have hle : Module.finrank F D ≤ Module.finrank F V := Submodule.finrank_le D
    have ht : D = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    rw [if_neg hz, if_pos ht, zero_add, ht, finrank_top, hd, Nat.sub_self, pow_zero]
  change (∑ D : I, p ^ (1 - Module.finrank F D)) ≤ _
  rw [Finset.sum_congr rfl (fun D _ => hw D), Finset.sum_add_distrib,
    Fintype.sum_ite_eq' (⊥ : I) (fun _ => p), Fintype.sum_ite_eq' (⊤ : I) (fun _ => 1)]

/-- A family of subspaces that split along complementary blocks is
bounded by the product of the two scalar codimension sums. -/
theorem sum_codimension_weights_le_product_of_splitting
    {V : Type*} [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (A W : Submodule (ZMod p) V) (hc : IsCompl A W) (P : Submodule (ZMod p) V → Prop)
    (hs : ∀ D, P D → D = (D ⊓ A) ⊔ (D ⊓ W))
    [Fintype {D : Submodule (ZMod p) V // P D}]
    [Fintype (Submodule (ZMod p) A)] [Fintype (Submodule (ZMod p) W)] :
    let F := ZMod p
    (∑ D : {D : Submodule F V // P D}, p ^ (Module.finrank F V - Module.finrank F D.val)) ≤
      (∑ U : Submodule F A, p ^ (Module.finrank F A - Module.finrank F U)) *
      ∑ U : Submodule F W, p ^ (Module.finrank F W - Module.finrank F U) := by
  classical
  let F := ZMod p
  let I := {D : Submodule F V // P D}
  let T := Submodule F A × Submodule F W
  let f (D : I) : T := (D.val.comap A.subtype, D.val.comap W.subtype)
  have heA (D : I) : (f D).1.map A.subtype = D.val ⊓ A := by
    change (D.val.comap A.subtype).map A.subtype = _
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  have heW (D : I) : (f D).2.map W.subtype = D.val ⊓ W := by
    change (D.val.comap W.subtype).map W.subtype = _
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  have hf : Function.Injective f := by
    intro x y he
    have h₁ := congrArg (fun z : T => z.1.map A.subtype) he
    have h₂ := congrArg (fun z : T => z.2.map W.subtype) he
    rw [heA x, heA y] at h₁
    rw [heW x, heW y] at h₂
    exact Subtype.ext ((hs x.val x.property).trans ((congrArg₂ (· ⊔ ·) h₁ h₂).trans (hs y.val y.property).symm))
  let weight (z : T) := p ^ (Module.finrank F A - Module.finrank F z.1) *
    p ^ (Module.finrank F W - Module.finrank F z.2)
  have hw (D : I) : p ^ (Module.finrank F V - Module.finrank F D.val) = weight (f D) := by
    have hdim := Submodule.finrank_add_eq_of_isCompl hc
    change Module.finrank F A + Module.finrank F W = Module.finrank F V at hdim
    have hA := (Submodule.equivMapOfInjective A.subtype A.subtype_injective (f D).1).finrank_eq
    have hW := (Submodule.equivMapOfInjective W.subtype W.subtype_injective (f D).2).finrank_eq
    rw [heA D] at hA
    rw [heW D] at hW
    have hD := Submodule.finrank_sup_add_finrank_inf_eq (D.val ⊓ A) (D.val ⊓ W)
    have hbot : (D.val ⊓ A) ⊓ (D.val ⊓ W) = ⊥ :=
      (hc.disjoint.mono inf_le_right inf_le_right).eq_bot
    rw [hbot, finrank_bot, add_zero, ← hs D.val D.property] at hD
    change Module.finrank F D.val =
      Module.finrank F (D.val ⊓ A : Submodule F V) + Module.finrank F (D.val ⊓ W : Submodule F V) at hD
    change Module.finrank F (f D).1 = Module.finrank F (D.val ⊓ A : Submodule F V) at hA
    change Module.finrank F (f D).2 = Module.finrank F (D.val ⊓ W : Submodule F V) at hW
    have h₁ : Module.finrank F (f D).1 ≤ Module.finrank F A := Submodule.finrank_le _
    have h₂ : Module.finrank F (f D).2 ≤ Module.finrank F W := Submodule.finrank_le _
    change _ = p ^ (Module.finrank F A - Module.finrank F (f D).1) *
      p ^ (Module.finrank F W - Module.finrank F (f D).2)
    rw [← pow_add]
    congr 1
    omega
  change (∑ D : I, p ^ (Module.finrank F V - Module.finrank F D.val)) ≤ _
  calc
    _ = ∑ D : I, weight (f D) := Finset.sum_congr rfl (fun D _ => hw D)
    _ = ∑ z ∈ Finset.univ.image f, weight z := by rw [Finset.sum_image hf.injOn]
    _ ≤ ∑ z : T, weight z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro U _
      simp only [weight, Finset.mul_sum]
      rfl

/-- A nonscalar central element in a coprime four-space restricts the total
invariant codimension weight to at most the field sixth power plus its square. -/
theorem sum_invariant_codimension_weights_le_of_nonscalar_central_four
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hG : IsPGroup q G) (hc : p.Coprime q)
    (ρ : G →* V ≃ₗ[ZMod p] V) (g : G) (hg : ∀ h : G, g * h = h * g)
    (hd : Module.finrank (ZMod p) V = 4)
    (hn : ∀ c : ZMod p, Module.End.eigenspace (ρ g).toLinearMap c ≠ ⊤)
    [Fintype {D : Submodule (ZMod p) V // ∀ g, ∀ v ∈ D, ρ g v ∈ D}] :
    (∑ D : {D : Submodule (ZMod p) V // ∀ g, ∀ v ∈ D, ρ g v ∈ D},
      p ^ (4 - Module.finrank (ZMod p) D.val)) ≤ p ^ 6 + p ^ 2 := by
  classical
  let F := ZMod p
  let stable (D : Submodule F V) := ∀ g, ∀ v ∈ D, ρ g v ∈ D
  let I := {D : Submodule F V // stable D}
  let T := (ρ g).toLinearMap
  let R (k : ℕ) := {D : Submodule F V // Module.finrank F D = k ∧ stable D}
  change Module.finrank F V = 4 at hd
  change (∑ D : I, p ^ (4 - Module.finrank F D.val)) ≤ _
  by_cases he : ∃ c : F, Module.End.HasEigenvalue T c
  · obtain ⟨c, hc'⟩ := he
    let A := Module.End.eigenspace T c
    obtain ⟨W, hAW, _, hsplit⟩ := exists_invariant_complement_splitting_at_central_eigenspace hG hc ρ g hg c
    let : Fintype (Submodule F A) := Fintype.ofFinite _
    let : Fintype (Submodule F W) := Fintype.ofFinite _
    have hdim := Submodule.finrank_add_eq_of_isCompl hAW
    change Module.finrank F A + Module.finrank F W = Module.finrank F V at hdim
    have hA₀ : 0 < Module.finrank F A :=
      Nat.pos_of_ne_zero (fun hz => hc' (Submodule.finrank_eq_zero.mp hz))
    have hA₄ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (hn c))
    rw [finrank_top, hd] at hA₄
    have hb := sum_codimension_weights_le_product_of_splitting A W hAW stable hsplit
    change _ ≤ (∑ U : Submodule F A, p ^ (Module.finrank F A - Module.finrank F U)) *
      ∑ U : Submodule F W, p ^ (Module.finrank F W - Module.finrank F U) at hb
    rw [hd] at hb
    have hnum₁ : (p + 1) * (p ^ 3 + 1 + (p ^ 2 + p + 1) * (p ^ 2 + p)) ≤ p ^ 6 + p ^ 2 := by
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
      nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 4),
        Nat.zero_le (x ^ 5), Nat.zero_le (x ^ 6)]
    have hnum₂ : (2 * p ^ 2 + p + 1) * (2 * p ^ 2 + p + 1) ≤ p ^ 6 + p ^ 2 := by
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
      nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 4),
        Nat.zero_le (x ^ 5), Nat.zero_le (x ^ 6)]
    have hcases : Module.finrank F A = 1 ∨ Module.finrank F A = 2 ∨ Module.finrank F A = 3 := by
      change Module.finrank F A < 4 at hA₄
      omega
    rcases hcases with h | h | h
    · have hW : Module.finrank F W = 3 := by omega
      rw [h, hW] at hb
      exact hb.trans ((Nat.mul_le_mul (sum_codimension_weights_le_of_finrank_one h)
        (sum_codimension_weights_le_of_finrank_three hW)).trans hnum₁)
    · have hW : Module.finrank F W = 2 := by omega
      rw [h, hW] at hb
      exact hb.trans ((Nat.mul_le_mul (sum_codimension_weights_le_of_finrank_two h)
        (sum_codimension_weights_le_of_finrank_two hW)).trans hnum₂)
    · have hW : Module.finrank F W = 1 := by omega
      rw [h, hW] at hb
      rw [Nat.mul_comm] at hnum₁
      exact hb.trans ((Nat.mul_le_mul (sum_codimension_weights_le_of_finrank_three h)
        (sum_codimension_weights_le_of_finrank_one hW)).trans hnum₁)
  have he₁ (D : Submodule F V) (hd : Module.finrank F D = 1) (hD : stable D) : False := by
    obtain ⟨c, hc', _⟩ := exists_eigenspace_containing_invariant_line T D hd (hD g)
    exact he ⟨c, hc'⟩
  let : IsEmpty (R 1) := ⟨fun D => he₁ D.val D.property.1 D.property.2⟩
  let : IsEmpty (R 3) := ⟨fun D => by
    obtain ⟨W, hW, hWi⟩ := exists_invariant_complement_of_coprime_action hG hc ρ D.val D.property.2
    have hh := Submodule.finrank_add_eq_of_isCompl hW
    change Module.finrank F D.val + Module.finrank F W = Module.finrank F V at hh
    rw [D.property.1, hd] at hh
    exact he₁ W (by omega) hWi⟩
  have hb := card_invariant_planes_le_of_invariant_line_count_four hG hc ρ hd
  change Nat.card (R 2) ≤ (Nat.card (R 1)) ^ 2 + (p ^ 2 + 1) at hb
  rw [Nat.card_of_isEmpty (α := R 1), zero_pow (by decide), zero_add] at hb
  have hz : Nat.card (R 0) ≤ 1 := by
    let : Subsingleton (R 0) := ⟨fun x y => Subtype.ext
      ((Submodule.finrank_eq_zero.mp x.property.1).trans (Submodule.finrank_eq_zero.mp y.property.1).symm)⟩
    exact (Nat.card_le_card_of_injective (fun _ : R 0 => ()) (fun _ _ _ => Subsingleton.elim _ _)).trans_eq Nat.card_unique
  have ht : Nat.card (R 4) ≤ 1 := by
    let : Subsingleton (R 4) := ⟨fun x y => Subtype.ext
      ((Submodule.eq_top_of_finrank_eq (x.property.1.trans hd.symm)).trans
        (Submodule.eq_top_of_finrank_eq (y.property.1.trans hd.symm)).symm)⟩
    exact (Nat.card_le_card_of_injective (fun _ : R 4 => ()) (fun _ _ _ => Subsingleton.elim _ _)).trans_eq Nat.card_unique
  rw [sum_submodule_codimension_weights_eq_rank_sum hd stable,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change Nat.card (R 0) * p ^ 4 + (Nat.card (R 1) * p ^ 3 +
    (Nat.card (R 2) * p ^ 2 + (Nat.card (R 3) * p ^ 1 + (Nat.card (R 4) * p ^ 0 + 0)))) ≤ _
  rw [Nat.card_of_isEmpty (α := R 1), Nat.card_of_isEmpty (α := R 3), zero_mul, zero_mul,
    zero_add, zero_add, pow_zero, mul_one, add_zero]
  have h := Nat.add_le_add (Nat.mul_le_mul_right (p ^ 4) hz)
    (Nat.add_le_add (Nat.mul_le_mul_right (p ^ 2) hb) ht)
  refine h.trans ?_
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
  nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 4),
    Nat.zero_le (x ^ 5), Nat.zero_le (x ^ 6)]

/-- The two graph contributions and the zero subspace cover twice the
nonscalar four-space bound. -/
theorem twice_nonscalar_four_space_bound_le_codimension_weights {V : Type*}
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    [Fintype (Submodule (ZMod p) V)] (hd : Module.finrank (ZMod p) V = 4) :
    2 * (p ^ 6 + p ^ 2) ≤ ∑ D : Submodule (ZMod p) V, p ^ (4 - Module.finrank (ZMod p) D) := by
  let F := ZMod p
  let I := Submodule F V
  let R (k : ℕ) := {D : I // Module.finrank F D = k ∧ True}
  let : Fintype {D : I // True} := Fintype.ofFinite _
  change Module.finrank F V = 4 at hd
  let : Nonempty (R 0) := ⟨⟨⊥, finrank_bot F V, trivial⟩⟩
  have hz : 1 ≤ Nat.card (R 0) := Nat.card_pos
  have he (k : ℕ) : Nat.card (R k) = Nat.card {D : I // Module.finrank F D = k} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => ⟨And.left, fun h => ⟨h, trivial⟩⟩))
  have h₁ := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := 1)
    (show 1 ≤ Module.finrank F V by omega)
  have h₂ := prime_pow_mul_le_card_submodules_finrank (V := V) (p := p) (k := 2)
    (show 2 ≤ Module.finrank F V by omega)
  rw [hd, ← he] at h₁ h₂
  change p ^ 3 ≤ Nat.card (R 1) at h₁
  change p ^ 4 ≤ Nat.card (R 2) at h₂
  rw [← Equiv.sum_comp (Equiv.subtypeUnivEquiv (fun _ : I => True.intro))
    (fun D : I => p ^ (4 - Module.finrank F D))]
  change _ ≤ ∑ D : {D : I // True}, p ^ (4 - Module.finrank F D.val)
  rw [sum_submodule_codimension_weights_eq_rank_sum hd (fun _ => True),
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  change _ ≤ Nat.card (R 0) * p ^ 4 + (Nat.card (R 1) * p ^ 3 +
    (Nat.card (R 2) * p ^ 2 + (Nat.card (R 3) * p ^ 1 + (Nat.card (R 4) * p ^ 0 + 0))))
  have h₀ := Nat.mul_le_mul_right (p ^ 4) hz
  have h₁' := Nat.mul_le_mul_right (p ^ 3) h₁
  have h₂' := Nat.mul_le_mul_right (p ^ 2) h₂
  rw [one_mul] at h₀
  rw [← pow_add] at h₁' h₂'
  change p ^ 6 ≤ _ at h₁' h₂'
  have hle : 2 * p ^ 2 ≤ p ^ 4 := by
    have hp₁ : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hp₂ : p ≤ p ^ 2 := by nlinarith
    rw [show p ^ 4 = p ^ 2 * p ^ 2 by rw [← pow_add]]
    exact Nat.mul_le_mul_right _ (hp₁.trans hp₂)
  omega

/-- A projection with a nonscalar element fits the nonscalar four-space weight. -/
theorem split_projection_fiber_le_of_nonscalar_four_space_element
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hp : 3 ≤ p) (hG : IsPGroup q G) (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (J : Subgroup G) (g : J)
    (hn : ∀ c : ZMod p, Module.End.eigenspace
      (quotientModuleAction ρ L hL g.val).toLinearMap c ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    Nat.card {K : {K : Subgroup E // B ≤ K} // K.val.map SemidirectProduct.rightHom = J} ≤ p ^ 6 + p ^ 2 := by
  classical
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let H := Subgroup.zpowers g.val
  let x : H := ⟨g.val, Subgroup.mem_zpowers _⟩
  let : CommGroup H := IsCyclic.commGroup
  let σ := β.comp H.subtype
  let T := {z : SplitIntervalCoordinates Y ρ L // z.val.1 = J}
  let I := {D : Submodule F Q // ∀ g, ∀ v ∈ D, σ g v ∈ D}
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype T := Fintype.ofFinite _
  let : Fintype I := Fintype.ofFinite _
  have hHJ : H ≤ J := Subgroup.zpowers_le.mpr g.property
  obtain ⟨f, hf, hw⟩ := exists_weighted_coefficient_coordinate_embedding Y ρ L J
  have hstable (z : T) : ∀ g, ∀ v ∈ f z, σ g v ∈ f z := by
    intro g v hv
    rw [(hw z).1] at hv ⊢
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_map.mpr ⟨ρ g.val u, z.val.property.2.2 g.val (z.property.symm ▸ hHJ g.property) u hu, rfl⟩
  let t (z : T) : I := ⟨f z, hstable z⟩
  have ht : Function.Injective t := fun _ _ h => hf (congrArg Subtype.val h)
  let weight (D : I) := p ^ (4 - Module.finrank F D.val)
  dsimp only
  rw [split_projection_fiber_card_eq_coordinate_sum hc Y ρ L (fun g _ => hL g) hi J]
  calc
    _ ≤ ∑ z : T, weight (t z) := Finset.sum_le_sum (fun z _ => by
      have hh := (hw z).2
      change _ ≤ p ^ (Module.finrank F Q - Module.finrank F (f z)) at hh
      rwa [hd] at hh)
    _ = ∑ D ∈ Finset.univ.image t, weight D := by rw [Finset.sum_image ht.injOn]
    _ ≤ ∑ D : I, weight D := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := sum_invariant_codimension_weights_le_of_nonscalar_central_four
      hp (hG.to_subgroup H) hc σ x (mul_comm x) hd hn

/-- A proper heavy subgroup fits the scalar comparison if the elementary projection has index at least a prime cube. -/
theorem split_prime_power_total_comparison_of_proper_subgroup_weight_gap
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p q b : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hc : p.Coprime q) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = q ^ (b + 1))
    (hb : 2 ≤ b) (hm : orderOf (p : ZMod q) = 1)
    [Fintype (Submodule (ZMod p) (V ⧸ L))]
    (N : ℕ) (S : Subgroup G) (hYS : Y ≤ S) (hS : S ≠ ⊤)
    (hNR : 2 * N ≤ ∑ D : Submodule (ZMod p) (V ⧸ L),
      p ^ (Module.finrank (ZMod p) (V ⧸ L) - Module.finrank (ZMod p) D))
    (hout : ∀ J : Subgroup G, ¬ J ≤ S →
      let E := Multiplicative V ⋊[linearActionMulAut ρ] G
      let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
      Nat.card {U : {U : Subgroup E // B ≤ U} // U.val.map SemidirectProduct.rightHom = J} ≤ N) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  classical
  let F := ZMod p
  let Fq := ZMod q
  let Q := V ⧸ L
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
  let Z := {U : Subgroup E // B ≤ U}
  let I := {J : Subgroup G // Y ≤ J}
  let I₀ := {J : I // J.val ≤ S}
  let C := Nat.card (Submodule F Q)
  let R := ∑ D : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F D)
  let W := Fin b → Fq
  let W₁ := W × Fq
  let T := Multiplicative W₁
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype Q := Fintype.ofFinite _
  have hnR : 2 * N ≤ R := hNR
  have hCR : C ≤ R := by
    change Nat.card (Submodule F Q) ≤ _
    rw [Nat.card_eq_fintype_card]
    calc
      _ = ∑ _ : Submodule F Q, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  have hsource : Nat.card Z ≤ N * Nat.card I + (R - N) * Nat.card I₀ := by
    apply split_interval_card_le_of_marked_projection_bounds Y ρ L (fun g _ => hL g) (fun J => J ≤ S)
    intro J
    dsimp only
    by_cases hJ : J ≤ S
    · rw [if_pos hJ]
      have hh := split_projection_fiber_le_of_full_codimension_weights hc Y ρ L (fun g _ => hL g) hi J
      exact hh.trans (by change R ≤ N + (R - N); omega)
    · rw [if_neg hJ, add_zero]
      exact hout J hJ
  have hSub (X : Type) [AddCommGroup X] [Module Fq X] :
      Nat.card (Subgroup (Multiplicative X)) = Nat.card (Submodule Fq X) :=
    Nat.card_congr (AddSubgroup.toSubgroup.toEquiv.symm.trans (AddSubgroup.toZModSubmodule q).toEquiv)
  have hW : Module.finrank Fq W = b := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hW₁ : Module.finrank Fq W₁ = b + 1 := by rw [Module.finrank_prod, hW, Module.finrank_self]
  have hI : Nat.card I ≤ Nat.card (Submodule Fq W₁) := by
    obtain ⟨z, _⟩ := prime_power_interval_rank_embedding Y hi
    let f : (Fin (b + 1) → Fq) ≃ₗ[Fq] W₁ := LinearEquiv.ofFinrankEq _ _
      (by rw [hW₁, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    exact (Finite.card_le_of_embedding z).trans_eq
      ((Nat.card_congr f.toAddEquiv.toMultiplicative.mapSubgroup.toEquiv).trans (hSub W₁))
  have hpq := (Fact.out : q.Prime).two_le
  obtain ⟨d, _, hdS⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp
    (hi ▸ Subgroup.index_dvd_of_le hYS)
  have hdpos : 1 ≤ d := by
    by_contra! h
    have hz : d = 0 := by omega
    exact hS (Subgroup.index_eq_one.mp (by simpa [hz] using hdS))
  have hqS : q ≤ S.index := by
    rw [hdS]
    simpa only [pow_one] using Nat.pow_le_pow_right (Fact.out : q.Prime).pos hdpos
  obtain ⟨c, _, hcS⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp
    (hi ▸ Subgroup.relIndex_dvd_index_of_le hYS)
  have hcb : c ≤ b := by
    have hh := Subgroup.relIndex_mul_index hYS
    rw [hi, hcS] at hh
    have hh' := (Nat.mul_le_mul_left (q ^ c) hqS).trans_eq hh
    rw [← pow_succ] at hh'
    exact Nat.le_of_add_le_add_right ((pow_le_pow_iff_right₀ (by omega : 1 < q)).mp hh')
  have hI₀ : Nat.card I₀ ≤ Nat.card (Submodule Fq W) :=
    (card_projection_interval_inside_le_elementary Y S hcS hcb).trans_eq (hSub W)
  have hM : 3 * Nat.card (Submodule Fq W) ≤ Nat.card (Submodule Fq W₁) := by
    have hh := card_submodule_mul_prime_add_one_le_prod_field (V := W) (p := q) (by rwa [hW])
    rw [Nat.mul_comm] at hh
    exact (Nat.mul_le_mul_right _ (show 3 ≤ q + 1 by omega)).trans hh
  have hbound := (hsource.trans (Nat.add_le_add (Nat.mul_le_mul_left N hI) (Nat.mul_le_mul_left _ hI₀))).trans
    (three_space_weight_comparison_of_count_gap hnR hCR le_rfl hM)
  -- The marked model uses the final coordinate of the elementary binary projection.
  have hdiv : q ∣ Nat.card (ZMod p) - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
    simpa only [pow_one] using (prime_dvd_pow_sub_one_iff_order_dvd (p := p) (q := q) (i := 1)).mpr
      (hm ▸ dvd_rfl)
  obtain ⟨ψ, hψ⟩ := exists_injective_prime_character_into_field_units hdiv
  let pr : T →* Multiplicative Fq :=
    { toFun := fun x => Multiplicative.ofAdd (Multiplicative.toAdd x).2,
      map_one' := rfl, map_mul' := fun _ _ => rfl }
  let χ := ψ.comp pr
  let α := (extensionFieldUnitAction F F Q).comp χ
  let D := Multiplicative Q ⋊[linearActionMulAut α] T
  have hT : Nat.card T = q ^ (b + 1) := by
    change Nat.card W₁ = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Fq), hW₁, ZMod.card]
  have hinactive := (card_inactive_last_coordinate_projections_le (A := W) ψ hψ).trans_eq (hSub W)
  have hsum : Nat.card {J : Subgroup T // χ.comp J.subtype = 1} +
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} = Nat.card (Subgroup T) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun J : Subgroup T => χ.comp J.subtype = 1))
  have hmark : Nat.card (Submodule Fq W₁) - Nat.card (Submodule Fq W) ≤
      Nat.card {J : Subgroup T // χ.comp J.subtype ≠ 1} := by
    rw [hSub W₁] at hsum
    change Nat.card {J : Subgroup T // χ.comp J.subtype = 1} ≤ Nat.card (Submodule Fq W) at hinactive
    omega
  have hmodel := scalar_model_card_ge_of_codimension_weights (V := Q) hc hT χ
  dsimp only at hmodel
  have hh := hbound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (R - C) hmark) _)
  rw [← hSub W₁] at hh
  refine ⟨D, inferInstance, ?_, hh.trans hmodel⟩
  have hQ : Nat.card Q = p ^ (Module.finrank F V - Module.finrank F L) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), ZMod.card]
    congr 1
    have hh := L.finrank_quotient_add_finrank
    dsimp [F, Q] at hh ⊢
    omega
  have htop : splitKernelIntersection ρ (⊤ : Subgroup E) = ⊤ := by
    ext x
    simp only [mem_splitKernelIntersection, Subgroup.mem_top, Submodule.mem_top]
  change Nat.card D = B.index
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hT,
    ← Subgroup.relIndex_top_right, splitSubgroup_relIndex ρ B ⊤ le_top,
    splitCoordinateSubgroup_kernelIntersection, splitCoordinateSubgroup_map_right,
    Subgroup.map_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Subgroup.relIndex_top_right, hi, htop, finrank_top]
  exact congrArg (· * q ^ (b + 1)) hQ

/-- For a proper scalar preimage and projected index at least eight,
the binary comparison uses the outside-fiber bound and one scalar mark. -/
theorem split_prime_power_total_comparison_four_of_binary_proper_scalar_preimage
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p b : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ (b + 1))
    (hb : 2 ≤ b) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod 2) = 1)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype = 1)
    (hs : (extensionFieldUnitAction (ZMod p) (ZMod p) (V ⧸ L)).range.comap
      (quotientModuleAction ρ L hL) ≠ ⊤) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let S := (extensionFieldUnitAction F F Q).range.comap β
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  let : Fintype (Submodule F Q) := Fintype.ofFinite _
  have hp : 3 ≤ p := by
    have hp₂ := (Fact.out : p.Prime).two_le
    have hn : p ≠ 2 := by
      intro h
      subst p
      simp at hc
    omega
  have hYS : Y ≤ S := by
    intro g hg
    change β g ∈ (extensionFieldUnitAction F F Q).range
    rw [show β g = 1 from DFunLike.congr_fun hY (⟨g, hg⟩ : Y)]
    exact Subgroup.one_mem _
  have hR := twice_nonscalar_four_space_bound_le_codimension_weights (V := Q) hd
  refine split_prime_power_total_comparison_of_proper_subgroup_weight_gap
    hc Y ρ L hL hi hb hm (p ^ 6 + p ^ 2) S hYS hs ?_ ?_
  · change 2 * (p ^ 6 + p ^ 2) ≤ ∑ D : Submodule F Q, p ^ (Module.finrank F Q - Module.finrank F D)
    have hd' : Module.finrank F Q = 4 := hd
    rw [hd']
    exact hR
  · intro J hJ
    have hg : ∃ g : J, β g.val ∉ (extensionFieldUnitAction F F Q).range := by
      by_contra hn
      push Not at hn
      exact hJ (fun g hg => hn ⟨g, hg⟩)
    obtain ⟨g, hg⟩ := hg
    refine split_projection_fiber_le_of_nonscalar_four_space_element hp hG hc Y ρ L hL hi hd J g ?_
    intro c he
    have hscalar (v : Q) : β g.val v = c • v :=
      Module.End.mem_eigenspace_iff.mp (he ▸ Submodule.mem_top)
    have hc' : c ≠ 0 := by
      intro hz
      have hd' : Module.finrank F Q = 4 := hd
      let : Nontrivial Q := Module.nontrivial_of_finrank_pos (by rw [hd']; decide)
      obtain ⟨v, hv⟩ := exists_ne (0 : Q)
      apply hv
      apply (β g.val).injective
      rw [hscalar, hz, zero_smul, map_zero]
    apply hg
    refine ⟨Units.mk0 c hc', ?_⟩
    apply LinearEquiv.ext
    intro v
    exact (hscalar v).symm

/-- For projected index at least eight, both the scalar and nonscalar
binary four-space actions with trivial bottom admit the comparison. -/
theorem split_prime_power_total_comparison_four_of_binary_trivial_bottom_large_index
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ a)
    (ha : 3 ≤ a) (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod 2) = 1)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := ZMod p
  let Q := V ⧸ L
  let β := quotientModuleAction ρ L hL
  let s := extensionFieldUnitAction F F Q
  by_cases hs : s.range.comap β = ⊤
  · have hle : β.range ≤ s.range := by
      rintro x ⟨g, rfl⟩
      exact show g ∈ s.range.comap β from hs ▸ Subgroup.mem_top g
    let j : β.range →* s.range := β.range.subtype.codRestrict s.range fun x => hle x.property
    let : IsCyclic s.range := isCyclic_of_surjective s.rangeRestrict s.rangeRestrict_surjective
    let : IsCyclic β.range := isCyclic_of_injective j
      (fun x y h => Subtype.ext (congrArg (fun z : s.range => z.val) h))
    exact split_prime_power_total_comparison_of_trivial_bottom_and_cyclic_image hG hc Y ρ L hL hi hm hY
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    exact split_prime_power_total_comparison_four_of_binary_proper_scalar_preimage
      hG hc Y ρ L hL hi (by omega) hd hm hY hs

set_option maxHeartbeats 600000 in
private theorem scalar_coordinates_of_commuting_involutions
    {F V G : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Group G] {n : ℕ} (hd : Module.finrank F V = n) (h2 : (2 : F) ≠ 0)
    (ρ : G →* V ≃ₗ[F] V) (hc : ∀ g h, Commute (ρ g) (ρ h))
    (hs : ∀ g, ρ g ^ 2 = 1) :
    ∃ (e : V ≃ₗ[F] (Fin n → F)) (χ : Fin n → G →* Fˣ),
      ∀ g v k, e (ρ g v) k = (χ k g : F) * e v k := by
  classical
  let f (g : G) : Module.End F V := (ρ g).toLinearMap
  have hf (g : G) (v : V) : f g (f g v) = v := by
    simpa [f, pow_two] using DFunLike.congr_fun (hs g) v
  have hf2 (g : G) : f g ^ 2 = 1 := by
    ext v
    exact hf g v
  have hsemi (g : G) : (f g).IsFinitelySemisimple := by
    apply Module.End.IsSemisimple.isFinitelySemisimple
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C (1 : F) h2 one_ne_zero).squarefree
    simp [hf2]
  have hspan (g : G) : (⨆ c : F, (f g).eigenspace c) = ⊤ := by
    apply top_unique
    intro v _
    have hp : v + f g v ∈ (f g).eigenspace 1 := by
      rw [Module.End.mem_eigenspace_iff, map_add, hf, one_smul, add_comm]
    have hm : v - f g v ∈ (f g).eigenspace (-1) := by
      rw [Module.End.mem_eigenspace_iff, map_sub, hf, neg_one_smul, neg_sub]
    let W := ⨆ c : F, (f g).eigenspace c
    have hw : (2 : F) • v ∈ W := by
      rw [two_smul, ← show (v + f g v) + (v - f g v) = v + v by abel]
      exact W.add_mem (le_iSup (f g).eigenspace 1 hp) (le_iSup (f g).eigenspace (-1) hm)
    simpa [smul_smul, h2] using W.smul_mem (2 : F)⁻¹ hw
  have hall : (⨆ c : G → F, ⨅ g, (f g).eigenspace (c g)) = ⊤ := by
    have hcomm : Pairwise fun g h => Commute (f g) (f h) := by
      intro g h _
      ext v
      exact DFunLike.congr_fun (hc g h).eq v
    simpa only [(hsemi _).maxGenEigenspace_eq_eigenspace] using
      Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
        f hcomm (fun g => (hsemi g).iSup_maxGenEigenspace_eq_top_iff.mpr (hspan g))
  let T : Set V := {v | ∀ g : G, ∃ c : F, ρ g v = c • v}
  have hT : ⊤ ≤ Submodule.span F T := by
    rw [← hall]
    refine iSup_le fun c v hv => Submodule.subset_span ?_
    exact fun g => ⟨c g, Module.End.mem_eigenspace_iff.mp ((iInf_le (fun j => (f j).eigenspace (c j)) g) hv)⟩
  let b₀ := Module.Basis.ofSpan hT
  let e₀ := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b₀).symm.trans hd)
  let b := b₀.reindex e₀
  have hb (k : Fin n) : b k ∈ T := by
    exact Module.Basis.ofSpan_subset hT ⟨e₀.symm k, by rw [Module.Basis.reindex_apply]⟩
  choose c hc' using fun (k : Fin n) => hb k
  have hcancel (k : Fin n) (x y : F) (h : x • b k = y • b k) : x = y := by
    have he := congrArg (fun v => b.repr v k) h
    simpa using he
  have hnonzero (k : Fin n) (g : G) : c k g ≠ 0 := by
    intro he
    have hz : ρ g (b k) = ρ g 0 := by rw [hc', he, zero_smul, map_zero]
    exact b.ne_zero k ((ρ g).injective hz)
  let χ (k : Fin n) : G →* Fˣ :=
    { toFun := fun g => Units.mk0 (c k g) (hnonzero k g)
      map_one' := Units.ext (hcancel k _ _ (by simpa using (hc' k 1).symm))
      map_mul' := fun g h => Units.ext (hcancel k _ _ (by
        change c k (g * h) • b k = (c k g * c k h) • b k
        rw [← hc', map_mul, LinearEquiv.mul_apply, hc' k h, map_smul, hc' k g,
          smul_smul, mul_comm])) }
  refine ⟨b.equivFun, χ, fun g v k => ?_⟩
  let l := LinearMap.proj (R := F) (φ := fun _ : Fin n => F) k ∘ₗ b.equivFun.toLinearMap
  have he : l ∘ₗ f g = (χ k g : F) • l := by
    apply b.ext
    intro i
    change b.equivFun (ρ g (b i)) k = (c k g) • b.equivFun (b i) k
    rw [hc']
    by_cases h : i = k
    · subst i; simp
    · simp [h, Ne.symm h]
  exact LinearMap.congr_fun he v


/-- At binary projected index at most four, the action image is cyclic or
consists of commuting involutions. -/
theorem split_prime_power_total_comparison_four_of_binary_trivial_bottom_small_index
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (hi : Y.index = 2 ^ a) (ha : a ≤ 2)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod 2) = 1)
    (hY : (quotientModuleAction ρ L hL).comp Y.subtype = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L (fun g _ => hL g)
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let β := quotientModuleAction ρ L hL
  let H := β.range
  let : Finite H := Finite.of_surjective β.rangeRestrict β.rangeRestrict_surjective
  by_cases hcyc : IsCyclic H
  · exact split_prime_power_total_comparison_of_trivial_bottom_and_cyclic_image hG hc Y ρ L hL hi hm hY
  have hYker : Y ≤ β.ker := by
    intro g hg
    exact DFunLike.congr_fun hY ⟨g, hg⟩
  have hdiv := Subgroup.index_dvd_of_le hYker
  rw [Subgroup.index_ker β, hi] at hdiv
  obtain ⟨m, hmle, hcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hm₂ : m = 2 := by
    by_contra hn
    apply hcyc
    apply isCyclic_of_card_dvd_prime (p := 2)
    have h : m = 0 ∨ m = 1 := by omega
    change Nat.card ↥β.range ∣ 2
    rw [hcard]
    rcases h with rfl | rfl <;> decide
  have hfour : Nat.card H = 2 ^ 2 := by exact hcard.trans (congrArg (2 ^ ·) hm₂)
  have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hfour
  have hsquare (g : H) : g ^ 2 = 1 := by
    have hg := orderOf_dvd_natCard (x := g)
    rw [hfour] at hg
    obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg
    have hklt : k < 2 := by
      by_contra! h
      exact hcyc (isCyclic_iff_exists_orderOf_eq_natCard.mpr
        ⟨g, hk.trans (congrArg (2 ^ ·) (le_antisymm hkle h)) |>.trans hfour.symm⟩)
    apply orderOf_dvd_iff_pow_eq_one.mp
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> simp [hk]
  have hp : 3 ≤ p := by
    have hp₂ := (Fact.out : p.Prime).two_le
    have hn : p ≠ 2 := by
      intro h
      subst p
      simp at hc
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hn : ¬ p ∣ 2 := fun h => (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide) h)
    exact fun hz => hn ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp hz)
  let : Finite (V ⧸ L) := Finite.of_surjective L.mkQ L.mkQ_surjective
  have hβcomm (g h : G) : Commute (β g) (β h) :=
    congrArg Subtype.val (hcomm.is_comm.comm (β.rangeRestrict g) (β.rangeRestrict h))
  have hβsquare (g : G) : β g ^ 2 = 1 :=
    congrArg Subtype.val (hsquare (β.rangeRestrict g))
  obtain ⟨e, χ, he⟩ := scalar_coordinates_of_commuting_involutions hd h2 β hβcomm hβsquare
  exact split_prime_power_total_comparison_four_of_invariant_diagonal_trivial_bottom
    hp hG hc Y ρ L hL hi hm e χ he hY

/-- The order-one binary comparison in relative dimension four at every projected index. -/
theorem split_prime_power_total_comparison_four_of_order_one_binary
    {G V : Type u} [Group G] [Finite G] [AddCommGroup V] [Finite V]
    {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (hG : IsPGroup 2 G) (hc : p.Coprime 2) (Y : Subgroup G)
    (ρ : G →* V ≃ₗ[ZMod p] V) (L : Submodule (ZMod p) V)
    (hL : ∀ y ∈ Y, ∀ v ∈ L, ρ y v ∈ L) (hi : Y.index = 2 ^ a)
    (hd : Module.finrank (ZMod p) (V ⧸ L) = 4) (hm : orderOf (p : ZMod 2) = 1) :
    let E := Multiplicative V ⋊[linearActionMulAut ρ] G
    let B := splitCoordinateSubgroup Y ρ L hL
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := ZMod p
  let Q := V ⧸ L
  let : Finite Q := Finite.of_surjective L.mkQ L.mkQ_surjective
  by_cases hs : linearSubspaceStabilizer ρ L = ⊤
  swap
  · exact split_prime_power_total_comparison_four_of_one_dimensional_blocks_of_proper_stabilizer hG hc Y ρ L hL hi hd hm hs
  have hL' (g : G) : ∀ v ∈ L, ρ g v ∈ L :=
    (show g ∈ linearSubspaceStabilizer ρ L from hs ▸ Subgroup.mem_top g).1
  let β := quotientModuleAction ρ L hL'
  let A := linear_fixed_submodule Y β
  have hp : 3 ≤ p := by
    have hp₂ := (Fact.out : p.Prime).two_le
    have hn : p ≠ 2 := by
      intro h
      subst p
      simp at hc
    omega
  have hA := Submodule.finrank_le (R := F) A
  change Module.finrank F Q = 4 at hd
  rw [hd] at hA
  have hcases : Module.finrank F A ≤ 1 ∨ Module.finrank F A = 2 ∨
      Module.finrank F A = 3 ∨ Module.finrank F A = 4 := by omega
  rcases hcases with h | h | h | h
  · exact ⟨_, inferInstance, split_prime_power_total_comparison_of_invariant_fixed_rank_le_one
      hG hc Y ρ L hL' hi ((by decide : 3 ≤ 4).trans hd.ge) h⟩
  · exact ⟨_, inferInstance, split_prime_power_total_comparison_four_of_invariant_fixed_rank_two
      hp hG hc Y ρ L hL' hi hd h⟩
  · exact split_prime_power_total_comparison_four_of_invariant_fixed_rank_three hG hc Y ρ L hL' hi hd hm h
  · have htop : A = ⊤ := Submodule.eq_top_of_finrank_eq (h.trans hd.symm)
    have h₀ : β.comp Y.subtype = 1 := by
      apply MonoidHom.ext
      intro g
      apply LinearEquiv.ext
      intro v
      have hv : v ∈ A := htop ▸ Submodule.mem_top
      exact hv g.val g.property
    by_cases ha : 3 ≤ a
    · exact split_prime_power_total_comparison_four_of_binary_trivial_bottom_large_index
        hG hc Y ρ L hL' hi ha hd hm h₀
    · exact split_prime_power_total_comparison_four_of_binary_trivial_bottom_small_index
        hG hc Y ρ L hL' hi (by omega) hd hm h₀

/-- The binary order-one four-space comparison
lifts through a transitive Sylow restriction. -/
theorem coprime_prime_power_total_comparison_four_of_order_one_binary
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p a : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = 2 ^ a) (hc : p.Coprime 2)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hm : orderOf (p : ZMod 2) = 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.choice inferInstance
  let J := B.map S.rightHom
  let Y := J.subgroupOf (P : Subgroup G)
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  let ρ := linearizePrimeModuleAction p ((quotientConjAction S).comp (P : Subgroup G).subtype)
  have hy : Y.index = 2 ^ a :=
    (restrict_index J P (sylow_transitive J hi P)).trans hi
  let : Finite (Multiplicative V ⋊[linearActionMulAut ρ] (P : Subgroup G)) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hL, hidx, e, _⟩ := sylow_restricted_linear_interval S B hi hc P
  obtain ⟨D, _, hcard, hcount⟩ :=
    split_prime_power_total_comparison_four_of_order_one_binary
      P.isPGroup' hc Y ρ L hL hy hd hm
  exact ⟨D, inferInstance, hcard.trans hidx, (Finite.card_le_of_embedding e).trans hcount⟩

/-- The exact-index total comparison in the fourth active dimension
when the coefficient prime has multiplicative order one. -/
theorem coprime_prime_power_total_comparison_four_of_order_one
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) = 4)
    (hm : orderOf (p : ZMod q) = 1) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  by_cases hq : 3 < q
  · exact coprime_prime_power_total_comparison_four_of_order_one_of_projected_prime_gt_three
      S B hi hc hd hm hq
  have hq₂ := (Fact.out : q.Prime).two_le
  have h : q = 2 ∨ q = 3 := by omega
  rcases h with rfl | rfl
  · exact coprime_prime_power_total_comparison_four_of_order_one_binary S B hi hc hd hm
  · exact coprime_prime_power_total_comparison_four_of_order_one_ternary S B hi hc hd hm

/-- Every coprime elementary abelian layer of relative dimension at most four
admits the exact-index total comparison over a prime-power projected interval. -/
theorem coprime_prime_power_total_comparison_of_relative_dimension_le_four
    {G E V : Type u} [Group G] [Finite G] [Group E] [Finite E]
    [AddCommGroup V] [Finite V] {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative V) E G) (B : Subgroup E)
    (hi : (B.map S.rightHom).index = q ^ a) (hc : p.Coprime q)
    (hd :
      let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
      Module.finrank (ZMod p) (V ⧸ L) ≤ 4) :
    ∃ (D : Type u) (_ : Group D), Nat.card D = B.index ∧
      Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) := by
  let L : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p (M := V) (B.comap S.inl).toAddSubgroup
  change Module.finrank (ZMod p) (V ⧸ L) ≤ 4 at hd
  have hp0 : (p : ZMod q) ≠ 0 := fun h =>
    ((Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.symm) ((ZMod.natCast_eq_zero_iff p q).mp h)
  have hpos : 0 < orderOf (p : ZMod q) := (isUnit_iff_ne_zero.mpr hp0).isOfFinOrder.orderOf_pos
  by_cases hlt : Module.finrank (ZMod p) (V ⧸ L) < 4 * orderOf (p : ZMod q)
  · exact coprime_prime_power_total_comparison_below_fourth_active_dimension_all S B hi hc hlt
  have hdim : Module.finrank (ZMod p) (V ⧸ L) = 4 := by omega
  have hm : orderOf (p : ZMod q) = 1 := by omega
  exact coprime_prime_power_total_comparison_four_of_order_one S B hi hc hdim hm

end LeftToSolve.MO242299
