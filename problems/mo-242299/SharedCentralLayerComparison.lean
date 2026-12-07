import IntervalComparison

namespace LeftToSolve.MO242299

/-- Homomorphisms to a finite abelian p-group are detected on a Sylow subgroup
containing a Sylow subgroup of the bottom. Only the p-part of the index enters the bound. -/
theorem relative_hom_card_bound_of_prime_part {G A : Type*}
    [Group G] [Finite G] [CommGroup A] [Finite A] {p a : ℕ} (hp : p.Prime)
    (B : Subgroup G) (hA : Nat.card A = p ^ a) :
    Nat.card {f : G →* A // ∀ g ∈ B, f g = 1} ≤ Nat.card A ^ B.index.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  let S : Sylow p B := default
  obtain ⟨P, hP⟩ := S.exists_comap_subtype_eq
  let P₀ : Subgroup G := P
  let D := B.subgroupOf P₀
  let U := B ⊓ P₀
  have hUB : U.relIndex B = (S : Subgroup B).index := by
    change (U.comap B.subtype).index = _
    rw [Subgroup.comap_inf, show B.comap B.subtype = ⊤ from top_unique (fun g _ => g.property), top_inf_eq]
    exact congrArg Subgroup.index hP
  obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ D.index_dvd_card)
  have he : D.index * P₀.index = (S : Subgroup B).index * B.index := by
    change B.relIndex P₀ * P₀.index = _
    rw [← hUB, ← Subgroup.inf_relIndex_right B P₀]
    exact (Subgroup.relIndex_mul_index (show U ≤ P₀ from inf_le_right)).trans
      (Subgroup.relIndex_mul_index (show U ≤ B from inf_le_left)).symm
  have hdiv : p ^ b ∣ B.index := by
    have hh : p ^ b ∣ (S : Subgroup B).index * B.index :=
      ⟨P₀.index, he.symm.trans (congrArg (· * P₀.index) hb)⟩
    exact ((hp.coprime_iff_not_dvd.mpr S.not_dvd_index).pow_left b).dvd_mul_left.mp hh
  have hbound := (hp.pow_dvd_iff_le_factorization B.index_ne_zero_of_finite).mp hdiv
  let f (φ : {f : G →* A // ∀ g ∈ B, f g = 1}) : {f : P₀ →* A // ∀ g ∈ D, f g = 1} :=
    ⟨φ.val.comp P₀.subtype, fun g hg => φ.property g.val hg⟩
  have hf : Function.Injective f := by
    intro φ ψ heq
    have hcomp : φ.val.comp P₀.subtype = ψ.val.comp P₀.subtype := congrArg Subtype.val heq
    have hcop : P₀.index.Coprime (Nat.card A) := by
      rw [hA]
      exact ((hp.coprime_iff_not_dvd.mpr P.not_dvd_index).symm).pow_right _
    have hd := relative_hom_eq_one_of_coprime P₀ hcop (φ.val / ψ.val) (by
      intro g hg
      exact div_eq_one.mpr (DFunLike.congr_fun hcomp ⟨g, hg⟩))
    exact Subtype.ext (div_eq_one.mp hd)
  let : Finite {f : P₀ →* A // ∀ g ∈ D, f g = 1} :=
    Finite.of_injective (fun φ => (φ.val : P₀ → A))
      (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  exact (Nat.card_le_card_of_injective f hf).trans
    ((relative_hom_card_bound hp D hb).trans (Nat.pow_le_pow_right Nat.card_pos hbound))

/-- Count the lifts avoiding a central prime by the shared prime part. -/
theorem central_prime_avoiding_fiber_bound_of_prime_part {G : Type*}
    [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (J : Subgroup (G ⧸ N))
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N} ≤
      p ^ ((H.map (QuotientGroup.mk' N)).relIndex J).factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  apply central_quotient_fiber_bound_of H N hN J
  intro U A _ _ _ _ B hBi hA
  have hAp : Nat.card A = p := hA.trans hcard
  let : IsCyclic A := isCyclic_of_prime_card hAp
  let : CommGroup A := IsCyclic.commGroup
  have hh := relative_hom_card_bound_of_prime_part (a := 1) hp B (by simpa using hAp)
  rw [hBi, hAp] at hh
  exact hh

/-- The central prime fiber bound depends only on the shared prime's part
of the projected relative index, even in a mixed-prime quotient. -/
theorem central_prime_quotient_fiber_bound_of_prime_part {G : Type*}
    [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (J : Subgroup (G ⧸ N))
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J} ≤
      p ^ ((H.map (QuotientGroup.mk' N)).relIndex J).factorization p + 1 := by
  exact central_prime_quotient_fiber_bound_of H N J hp hcard _
    (central_prime_avoiding_fiber_bound_of_prime_part H N hN J hp hcard)

/-- Each graph has the order of its projection. The full lift also
includes the central factor. -/
theorem prod_projection_model_embedding {G C : Type*}
    [Group G] [Finite G] [Group C] [Finite C] [Nontrivial C] (J : Subgroup G) :
    ∃ f : Option (J →* C) ↪ {K : Subgroup (G × C) // K.map (MonoidHom.fst G C) = J},
      ∀ o, Nat.card ((f o).val : Subgroup (G × C)) =
        Nat.card J * (if o.isSome then 1 else Nat.card C) := by
  let F := {K : Subgroup (G × C) // K.map (MonoidHom.fst G C) = J}
  let graph (f : J →* C) : Subgroup (G × C) := (J.subtype.prod f).range
  have hgraph (f : J →* C) : (graph f).map (MonoidHom.fst G C) = J := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact y.property
    · intro hx
      exact ⟨(x, f ⟨x, hx⟩), ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have hfull : (J.prod (⊤ : Subgroup C)).map (MonoidHom.fst G C) = J := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy.1
    · intro hx
      exact ⟨(x, 1), ⟨hx, Subgroup.one_mem _⟩, rfl⟩
  have hne (f : J →* C) : graph f ≠ J.prod ⊤ := by
    intro he
    obtain ⟨c, hc⟩ := exists_ne (1 : C)
    have hm : (1, c) ∈ graph f := he.symm ▸ (show (1, c) ∈ J.prod ⊤ from
      ⟨J.one_mem, Subgroup.mem_top c⟩)
    obtain ⟨y, hy⟩ := hm
    have hy₀ : y = 1 := Subtype.ext (congrArg Prod.fst hy)
    exact hc ((congrArg Prod.snd hy).symm.trans (hy₀ ▸ map_one f))
  let lift : Option (J →* C) → F :=
    fun f => f.elim ⟨J.prod ⊤, hfull⟩ (fun φ => ⟨graph φ, hgraph φ⟩)
  have hlift : Function.Injective lift := by
    intro f g h
    cases f with
    | none =>
      cases g with
      | none => rfl
      | some g => exact (hne g (congrArg Subtype.val h).symm).elim
    | some f =>
      cases g with
      | none => exact (hne f (congrArg Subtype.val h)).elim
      | some g =>
        congr 1
        apply MonoidHom.ext
        intro x
        have he : graph f = graph g := congrArg Subtype.val h
        have hg : (x.val, f x) ∈ graph g := he ▸
          (show (x.val, f x) ∈ graph f from ⟨x, rfl⟩)
        obtain ⟨y, hy⟩ := hg
        have hy' : y = x := Subtype.ext (congrArg Prod.fst hy)
        exact (congrArg Prod.snd hy).symm.trans (congrArg g hy')
  refine ⟨⟨lift, hlift⟩, ?_⟩
  intro o
  cases o with
  | none =>
    change Nat.card (J.prod (⊤ : Subgroup C)) = Nat.card J * Nat.card C
    rw [Nat.card_congr (J.prodEquiv (⊤ : Subgroup C)).toEquiv, Nat.card_prod, Subgroup.card_top]
  | some f =>
    have hf : Function.Injective (J.subtype.prod f) :=
      fun x y h => Subtype.ext (congrArg Prod.fst h)
    change Nat.card (graph f) = Nat.card J * 1
    rw [mul_one]
    exact (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm

/-- Each homomorphism gives a graph over the chosen projection. The whole
central factor gives one additional lift. -/
theorem prod_projection_fiber_card_ge_homs {G C : Type*}
    [Group G] [Finite G] [Group C] [Finite C] [Nontrivial C] (J : Subgroup G) :
    Nat.card (J →* C) + 1 ≤
      Nat.card {K : Subgroup (G × C) // K.map (MonoidHom.fst G C) = J} := by
  obtain ⟨lift, _⟩ := prod_projection_model_embedding (C := C) J
  have hh := Nat.card_le_card_of_injective lift lift.injective
  let : Finite (J →* C) := Finite.of_injective (fun f : J →* C => (f : J → C)) DFunLike.coe_injective
  let : Fintype (J →* C) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hh
  exact hh

/-- Match lifts containing the central prime to full product lifts and
lifts avoiding it to graphs. This keeps the kernel contribution to order. -/
theorem lift_central_prime_embedding_of_projected_hom_counts
    {G T C : Type*} [Group G] [Finite G] [Group T] [Finite T] [Group C] [Finite C]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G) (hdisj : Disjoint H N)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) (hC : Nat.card C = p)
    (hi : Nat.card T = (H.map (QuotientGroup.mk' N)).index)
    (e : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ↪ Subgroup T)
    (hmodel : ∀ J, p ^ ((H.map (QuotientGroup.mk' N)).relIndex J.val).factorization p ≤ Nat.card (e J →* C)) :
    Nat.card (T × C) = H.index ∧
      ∃ i : {K : Subgroup G // H ≤ K} ↪ Subgroup (T × C),
        ∀ K, let J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} :=
          ⟨K.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.property⟩
        Nat.card (i K) * (H.map (QuotientGroup.mk' N)).relIndex J.val =
          Nat.card (e J) * H.relIndex K.val := by
  classical
  let q := QuotientGroup.mk' N
  let B := H.map q
  let I := {J : Subgroup (G ⧸ N) // B ≤ J}
  let S := {K : Subgroup G // H ≤ K}
  let f (K : S) : I := ⟨K.val.map q, Subgroup.map_mono K.property⟩
  let g (K : Subgroup (T × C)) := K.map (MonoidHom.fst T C)
  let A (J : I) := {K : Subgroup G // H ≤ K ∧ K.map q = J.val ∧ Disjoint K N}
  let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (hC.symm ▸ hp.one_lt)
  have hrel : H.relIndex N = p := by
    rw [← Subgroup.inf_relIndex_right, disjoint_iff.mp hdisj, Subgroup.relIndex_bot_left, hcard]
  have hidx := quotient_relIndex_mul N (show H ≤ ⊤ from le_top)
  rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N), Subgroup.relIndex_top_right,
    Subgroup.relIndex_top_right, Subgroup.relIndex_top_left, mul_one, hrel] at hidx
  refine ⟨by rw [Nat.card_prod, hi, hC, hidx], ?_⟩
  have hA (J : I) : Nat.card (A J) ≤ Nat.card (e J →* C) :=
    (central_prime_avoiding_fiber_bound_of_prime_part H N hN J.val hp hcard).trans (hmodel J)
  let j (J : I) : A J ↪ (e J →* C) := by
    let : Finite (e J →* C) :=
      Finite.of_injective (fun φ : e J →* C => (φ : e J → C)) DFunLike.coe_injective
    let : Fintype (A J) := Fintype.ofFinite _
    let : Fintype (e J →* C) := Fintype.ofFinite _
    exact (Function.Embedding.nonempty_of_card_le
      ((Nat.card_eq_fintype_card.symm.trans_le (hA J)).trans_eq Nat.card_eq_fintype_card)).some
  have hdis (K : Subgroup G) (h : ¬ N ≤ K) : Disjoint K N := by
    have hh := Subgroup.card_dvd_of_le (show K ⊓ N ≤ N from inf_le_right)
    rw [hcard] at hh
    rcases (Nat.dvd_prime hp).mp hh with h₁ | hp'
    · exact disjoint_iff.mpr (Subgroup.card_eq_one.mp h₁)
    · have hEq : K ⊓ N = N := Subgroup.eq_of_le_of_card_ge inf_le_right (hcard.trans hp'.symm).le
      exact (h (hEq ▸ inf_le_left)).elim
  have hmap (J : I) (K : {K : S // f K = J}) : K.val.val.map q = J.val :=
    congrArg Subtype.val K.property
  let o (J : I) (K : {K : S // f K = J}) : Option (e J →* C) :=
    if h : N ≤ K.val.val then none
    else some (j J ⟨K.val.val, K.val.property, hmap J K, hdis K.val.val h⟩)
  have ho (J : I) : Function.Injective (o J) := by
    intro K L h
    by_cases hK : N ≤ K.val.val <;> by_cases hL : N ≤ L.val.val
    · apply Subtype.ext
      apply Subtype.ext
      have hh := congrArg (Subgroup.comap q) ((hmap J K).trans (hmap J L).symm)
      simpa only [q, QuotientGroup.comap_map_mk', sup_eq_right.mpr hK, sup_eq_right.mpr hL] using hh
    · simp [o, hK, hL] at h
    · simp [o, hK, hL] at h
    · apply Subtype.ext
      apply Subtype.ext
      simp only [o, dif_neg hK, dif_neg hL, Option.some.injEq] at h
      exact congrArg (fun z : A J => z.val) ((j J).injective h)
  let m (J : I) := (prod_projection_model_embedding (C := C) (e J)).choose
  let k (J : I) : {K : S // f K = J} ↪ {K // g K = e J} := ⟨m J ∘ o J, (m J).injective.comp (ho J)⟩
  let i := (Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans
    ((e.sigmaMap k).trans (Equiv.sigmaFiberEquiv g).toEmbedding)
  refine ⟨i, ?_⟩
  intro K
  change Nat.card ((m (f K) (o (f K) ⟨K, rfl⟩)).val : Subgroup (T × C)) * B.relIndex (f K).val =
    Nat.card (e (f K)) * H.relIndex K.val
  rw [(prod_projection_model_embedding (C := C) (e (f K))).choose_spec, hC]
  have hsrc := quotient_relIndex_mul N K.property
  rw [hrel, prime_kernel_factor hp N K.val hcard] at hsrc
  change B.relIndex (f K).val * p = H.relIndex K.val * (if N ≤ K.val then 1 else p) at hsrc
  by_cases hk : N ≤ K.val
  · rw [if_pos hk, mul_one] at hsrc
    simp only [o, dif_pos hk, Option.isSome_none, Bool.false_eq_true, if_false]
    rw [← hsrc]
    ac_rfl
  · rw [if_neg hk] at hsrc
    have he := Nat.eq_of_mul_eq_mul_right hp.pos hsrc
    simp only [o, dif_neg hk, Option.isSome_some, if_true, mul_one, he]

/-- A projected subgroup embedding with enough homomorphisms to the shared
prime lifts through a central prime layer of a possibly nonsplit extension. -/
theorem lift_central_prime_comparison_of_projected_hom_counts
    {G T C : Type*} [Group G] [Finite G] [Group T] [Finite T] [Group C] [Finite C]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G) (hdisj : Disjoint H N)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) (hC : Nat.card C = p)
    (hi : Nat.card T = (H.map (QuotientGroup.mk' N)).index)
    (e : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ↪ Subgroup T)
    (hmodel : ∀ J, p ^ ((H.map (QuotientGroup.mk' N)).relIndex J.val).factorization p ≤ Nat.card (e J →* C)) :
    Nat.card (T × C) = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup (T × C)) := by
  obtain ⟨h, i, _⟩ :=
    lift_central_prime_embedding_of_projected_hom_counts H N hN hdisj hp hcard hC hi e hmodel
  exact ⟨h, Finite.card_le_of_embedding i⟩

/-- A direct elementary p-factor realizes the full p-rank worth of
homomorphisms on every model subgroup. -/
theorem elementary_factor_hom_card_ge {p : ℕ} [Fact p.Prime]
    {V T : Type*} [AddCommGroup V] [Finite V] [Module (ZMod p) V] [Group T] [Finite T]
    (hpT : p.Coprime (Nat.card T)) (J : Subgroup (Multiplicative V × T)) :
    p ^ (Nat.card J).factorization p ≤ Nat.card (J →* Multiplicative (ZMod p)) := by
  let F := ZMod p
  let E := Multiplicative V
  have hp := (Fact.out : p.Prime)
  have he : Nat.card E = p ^ Module.finrank F V := by
    change Nat.card V = _
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
  have hco : (⊥ : Subgroup E).index.Coprime (⊥ : Subgroup T).index := by
    rw [Subgroup.index_bot, Subgroup.index_bot, he]
    exact hpT.pow_left _
  obtain ⟨U, W, _, _, hJ⟩ := coprime_product_overgroup (⊥ : Subgroup E) (⊥ : Subgroup T)
    hco (K := J) (by rw [Subgroup.bot_prod_bot]; exact bot_le)
  subst J
  let D : Submodule F V := AddSubgroup.toZModSubmodule p (M := V) U.toAddSubgroup
  let f : U.prod W →* U := (MonoidHom.fst U W).comp (U.prodEquiv W).toMonoidHom
  have hf : Function.Surjective f := by
    intro u
    refine ⟨(U.prodEquiv W).symm (u, 1), ?_⟩
    change ((U.prodEquiv W) ((U.prodEquiv W).symm (u, 1))).1 = u
    rw [MulEquiv.apply_symm_apply]
  let g (ℓ : D →ₗ[F] F) : U.prod W →* Multiplicative F := ℓ.toAddMonoidHom.toMultiplicative.comp f
  have hg : Function.Injective g := by
    intro ℓ m h
    apply LinearMap.ext
    intro x
    obtain ⟨z, hz⟩ := hf (show U from x)
    have hh : ℓ (f z) = m (f z) := DFunLike.congr_fun h z
    rwa [hz] at hh
  have hU : Nat.card U = p ^ Module.finrank F D := by
    change Nat.card D = _
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
  have hW : ¬ p ∣ Nat.card W := fun hw =>
    (hp.coprime_iff_not_dvd.mp hpT) (hw.trans W.card_subgroup_dvd_card)
  have hpow : (Nat.card (U.prod W)).factorization p = Module.finrank F D := by
    rw [Nat.card_congr (U.prodEquiv W).toEquiv, Nat.card_prod,
      Nat.factorization_mul (ne_of_gt Nat.card_pos) (ne_of_gt Nat.card_pos), Finsupp.add_apply,
      hU, Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hW, add_zero]
  let : Finite (D →ₗ[F] F) := Finite.of_injective (fun ℓ : D →ₗ[F] F => (ℓ : D → F)) DFunLike.coe_injective
  have hdual : Nat.card (D →ₗ[F] F) = p ^ Module.finrank F D := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
    exact congrArg (p ^ ·) Subspace.dual_finrank_eq
  rw [hpow, ← hdual]
  let : Finite (U.prod W →* Multiplicative F) :=
    Finite.of_injective (fun φ : U.prod W →* Multiplicative F => (φ : U.prod W → Multiplicative F))
      DFunLike.coe_injective
  exact Nat.card_le_card_of_injective g hg

/-- The shared central prime lift retains a direct elementary factor
and preserves the relative p-part for another layer. If the projected
embedding preserves the full relative index, so does the lifted embedding. -/
theorem lift_central_prime_embedding_of_projected_prime_parts
    {G V T : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V] [Group T] [Finite T]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G) (hdisj : Disjoint H N)
    (hcard : Nat.card N = p) (hpT : p.Coprime (Nat.card T))
    (hi : Nat.card (Multiplicative V × T) = (H.map (QuotientGroup.mk' N)).index)
    (e : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ↪
      Subgroup (Multiplicative V × T))
    (he : ∀ J, ((H.map (QuotientGroup.mk' N)).relIndex J.val).factorization p ≤
      (Nat.card (e J)).factorization p) :
    let M := Multiplicative (V × ZMod p) × T
    Nat.card M = H.index ∧
      ∃ i : {K : Subgroup G // H ≤ K} ↪ Subgroup M,
        (∀ K, (H.relIndex K.val).factorization p ≤ (Nat.card (i K)).factorization p) ∧
        ((∀ J, Nat.card (e J) = (H.map (QuotientGroup.mk' N)).relIndex J.val) →
          ∀ K, Nat.card (i K) = H.relIndex K.val) := by
  let F := ZMod p
  let q := QuotientGroup.mk' N
  let B := H.map q
  let M₀ := (Multiplicative V × T) × Multiplicative F
  let M := Multiplicative (V × F) × T
  have hp := (Fact.out : p.Prime)
  obtain ⟨hc, i, hr⟩ := lift_central_prime_embedding_of_projected_hom_counts H N hN hdisj hp hcard
    (show Nat.card (Multiplicative F) = p from Nat.card_zmod p) hi e
    (fun J => (Nat.pow_le_pow_right hp.pos (he J)).trans (elementary_factor_hom_card_ge hpT (e J)))
  let f : M₀ ≃* M :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let j := i.trans f.mapSubgroup.toEmbedding
  have hj (K : {K : Subgroup G // H ≤ K}) : Nat.card (j K) = Nat.card (i K) :=
    (Nat.card_congr ((i K).equivMapOfInjective f.toMonoidHom f.injective).toEquiv).symm
  refine ⟨(Nat.card_congr f.symm.toEquiv).trans hc, j, ?_, ?_⟩
  · intro K
    let J : {J : Subgroup (G ⧸ N) // B ≤ J} := ⟨K.val.map q, Subgroup.map_mono K.property⟩
    have hh := hr K
    change Nat.card (i K) * B.relIndex J.val = Nat.card (e J) * H.relIndex K.val at hh
    have hx : B.relIndex J.val ≠ 0 := (B.subgroupOf J.val).index_ne_zero_of_finite
    have hy : H.relIndex K.val ≠ 0 := (H.subgroupOf K.val).index_ne_zero_of_finite
    have hfactor := congrArg (fun n : ℕ => n.factorization p) hh
    rw [Nat.factorization_mul (ne_of_gt Nat.card_pos) hx,
      Nat.factorization_mul (ne_of_gt Nat.card_pos) hy, Finsupp.add_apply, Finsupp.add_apply] at hfactor
    have hm := he J
    change (B.relIndex J.val).factorization p ≤ (Nat.card (e J)).factorization p at hm
    rw [hj]
    omega
  · intro h K
    let J : {J : Subgroup (G ⧸ N) // B ≤ J} := ⟨K.val.map q, Subgroup.map_mono K.property⟩
    have hh := hr K
    change Nat.card (i K) * B.relIndex J.val = Nat.card (e J) * H.relIndex K.val at hh
    rw [h J, mul_comm (B.relIndex J.val)] at hh
    rw [hj]
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (B.subgroupOf J.val).index_ne_zero_of_finite) hh

/-- The shared central prime lift preserves the comparison whenever
the projected embedding preserves the relative p-part and its model has a
direct elementary p-factor. -/
theorem lift_central_prime_comparison_of_projected_prime_parts
    {G V T : Type*} [Group G] [Finite G] [AddCommGroup V] [Finite V] [Group T] [Finite T]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G) (hdisj : Disjoint H N)
    (hcard : Nat.card N = p) (hpT : p.Coprime (Nat.card T))
    (hi : Nat.card (Multiplicative V × T) = (H.map (QuotientGroup.mk' N)).index)
    (e : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ↪
      Subgroup (Multiplicative V × T))
    (he : ∀ J, ((H.map (QuotientGroup.mk' N)).relIndex J.val).factorization p ≤
      (Nat.card (e J)).factorization p) :
    let M := (Multiplicative V × T) × Multiplicative (ZMod p)
    Nat.card M = H.index ∧ Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup M) := by
  apply lift_central_prime_comparison_of_projected_hom_counts H N hN hdisj Fact.out hcard
    (show Nat.card (Multiplicative (ZMod p)) = p from Nat.card_zmod p) hi e
  intro J
  exact (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (he J)).trans (elementary_factor_hom_card_ge hpT (e J))

/-- An elementary p-factor model with embedded subgroups of the original
relative indices. -/
def HasExactElementaryPrimeModel {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (V T : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (_ : Finite V)
    (_ : Group T) (_ : Finite T),
    p.Coprime (Nat.card T) ∧ Nat.card (Multiplicative V × T) = H.index ∧
      ∃ e : {K : Subgroup G // H ≤ K} ↪ Subgroup (Multiplicative V × T),
        ∀ K, Nat.card (e K) = H.relIndex K.val

/-- Factoring out a kernel below the bottom preserves every relative index. -/
theorem exact_elementary_prime_model_of_surjective_map
    {G Q : Type} [Group G] [Finite G] [Group Q] [Finite Q]
    (H : Subgroup G) (f : G →* Q) (hf : Function.Surjective f) (hker : f.ker ≤ H)
    {p : ℕ} [Fact p.Prime] (h : HasExactElementaryPrimeModel (H.map f) p) :
    HasExactElementaryPrimeModel H p := by
  obtain ⟨V, T, _, _, _, _, _, hpT, hc, e, he⟩ := h
  let i : {K : Subgroup G // H ≤ K} ↪ {J : Subgroup Q // H.map f ≤ J} :=
    { toFun := fun K => ⟨K.val.map f, Subgroup.map_mono K.property⟩
      inj' := by
        intro K L h
        have hh := congrArg (Subgroup.comap f) (congrArg Subtype.val h)
        apply Subtype.ext
        simpa only [Subgroup.comap_map_eq, sup_eq_left.mpr (hker.trans K.property),
          sup_eq_left.mpr (hker.trans L.property)] using hh }
  refine ⟨V, T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hpT, hc.trans (H.index_map_eq hf hker), i.trans e, ?_⟩
  intro K
  change Nat.card (e (i K)) = H.relIndex K.val
  rw [he]
  change (H.map f).relIndex (K.val.map f) = _
  rw [Subgroup.relIndex_map_map, sup_eq_left.mpr hker, sup_eq_left.mpr (hker.trans K.property)]

/-- The central prime lift preserves the exact elementary-factor model. -/
theorem exact_elementary_prime_model_lift_central_prime
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) {p : ℕ} [Fact p.Prime] (hcard : Nat.card N = p)
    (h : HasExactElementaryPrimeModel (H.map (QuotientGroup.mk' N)) p) :
    HasExactElementaryPrimeModel H p := by
  by_cases hNH : N ≤ H
  · exact exact_elementary_prime_model_of_surjective_map H _ (QuotientGroup.mk'_surjective N)
      ((QuotientGroup.ker_mk' N).symm ▸ hNH) h
  have hp := (Fact.out : p.Prime)
  have hdis : Disjoint H N := by
    have hd := Subgroup.card_dvd_of_le (show H ⊓ N ≤ N from inf_le_right)
    rw [hcard] at hd
    rcases (Nat.dvd_prime hp).mp hd with hz | he
    · exact disjoint_iff.mpr (Subgroup.card_eq_one.mp hz)
    · have hEq : H ⊓ N = N := Subgroup.eq_of_le_of_card_ge inf_le_right (hcard.trans he.symm).le
      exact (hNH (hEq ▸ inf_le_left)).elim
  obtain ⟨V, T, _, _, _, _, _, hpT, hc, e, he⟩ := h
  obtain ⟨hc', i, _, hi⟩ := lift_central_prime_embedding_of_projected_prime_parts
    H N hN hdis hcard hpT hc e (fun J => by rw [he])
  exact ⟨V × ZMod p, T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hpT, hc', i, hi he⟩

/-- A central p-group layer can be removed one prime-order subgroup at
a time while retaining an exact elementary-factor model. -/
theorem exact_elementary_prime_model_lift_central_pgroup
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) {p : ℕ} [Fact p.Prime] (hpN : IsPGroup p N)
    (h : HasExactElementaryPrimeModel (H.map (QuotientGroup.mk' N)) p) :
    HasExactElementaryPrimeModel H p := by
  suffices hall : ∀ (n : ℕ) (E : Type) [Group E] [Finite E] (B N : Subgroup E) [N.Normal],
      Nat.card N = n → N ≤ Subgroup.center E → IsPGroup p N →
      HasExactElementaryPrimeModel (B.map (QuotientGroup.mk' N)) p →
      HasExactElementaryPrimeModel B p from
    hall (Nat.card N) G H N rfl hN hpN h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ B N _ hn hN hpN h
    by_cases hbot : N = ⊥
    · exact exact_elementary_prime_model_of_surjective_map B _ (QuotientGroup.mk'_surjective N)
        (by rw [QuotientGroup.ker_mk', hbot]; exact bot_le) h
    obtain ⟨a, ha⟩ := hpN.exists_card_eq
    have ha₀ : a ≠ 0 := by
      intro hzero
      exact hbot (Subgroup.card_eq_one.mp (by simpa [hzero] using ha))
    have hd : p ∣ Nat.card N := ha.symm ▸ dvd_pow_self p ha₀
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
    let A := Subgroup.zpowers z.val
    have hAN : A ≤ N := Subgroup.zpowers_le.mpr z.property
    have hAc : A ≤ Subgroup.center E := hAN.trans hN
    let : A.Normal := by
      constructor
      intro x hx g
      rw [Subgroup.mem_center_iff.mp (hAc hx) g, mul_inv_cancel_right]
      exact hx
    have hA : Nat.card A = p :=
      (Nat.card_zpowers z.val).trans ((orderOf_injective N.subtype N.subtype_injective z).trans hz)
    let q := QuotientGroup.mk' A
    let N₀ := N.map q
    let : N₀.Normal := Subgroup.Normal.map ‹N.Normal› q (QuotientGroup.mk'_surjective A)
    have hN₀ : N₀ ≤ Subgroup.center (E ⧸ A) := by
      rintro _ ⟨x, hx, rfl⟩
      apply Subgroup.mem_center_iff.mpr
      intro g
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective A g
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hN hx) y]
    have hmul : p * Nat.card N₀ = Nat.card N := by
      let f := q.comp N.subtype
      have hker : f.ker = A.subgroupOf N := by
        change (QuotientGroup.mk' A).ker.comap N.subtype = _
        rw [QuotientGroup.ker_mk']
        rfl
      have hrange : f.range = N₀ := by
        rw [MonoidHom.range_comp, Subgroup.range_subtype]
      have hcard : Nat.card (A.subgroupOf N) = p :=
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAN).toEquiv).trans hA
      rw [← hcard, ← hker, ← hrange, ← Subgroup.index_ker, Subgroup.card_mul_index]
    have hlt : Nat.card N₀ < n :=
      hn ▸ hmul ▸ lt_mul_of_one_lt_left Nat.card_pos (Fact.out : p.Prime).one_lt
    let e := QuotientGroup.quotientQuotientEquivQuotient A N hAN
    let r := QuotientGroup.mk' N₀
    have he : ((B.map q).map r).map e.toMonoidHom = B.map (QuotientGroup.mk' N) := by
      rw [Subgroup.map_map, Subgroup.map_map]
      congr 1
    have hrec : HasExactElementaryPrimeModel ((B.map q).map r) p := by
      apply exact_elementary_prime_model_of_surjective_map _ e.toMonoidHom e.surjective
        (by rw [e.toMonoidHom.ker_eq_bot_iff.mpr e.injective]; exact bot_le)
      exact he.symm ▸ h
    apply exact_elementary_prime_model_lift_central_prime B A hAc hA
    exact ih _ hlt (E ⧸ A) (B.map q) N₀ rfl hN₀ (hpN.map q) hrec

end LeftToSolve.MO242299
