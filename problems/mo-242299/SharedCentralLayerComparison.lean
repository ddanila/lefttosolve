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

/-- The central prime fiber bound depends only on the shared prime's part
of the projected relative index, even in a mixed-prime quotient. -/
theorem central_prime_quotient_fiber_bound_of_prime_part {G : Type*}
    [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    (hN : N ≤ Subgroup.center G) (J : Subgroup (G ⧸ N))
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J} ≤
      p ^ ((H.map (QuotientGroup.mk' N)).relIndex J).factorization p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  apply central_prime_quotient_fiber_bound_of H N J hp hcard
  apply central_quotient_fiber_bound_of H N hN J
  intro U A _ _ _ _ B hBi hA
  have hAp : Nat.card A = p := hA.trans hcard
  let : IsCyclic A := isCyclic_of_prime_card hAp
  let : CommGroup A := IsCyclic.commGroup
  have hh := relative_hom_card_bound_of_prime_part (a := 1) hp B (by simpa using hAp)
  rw [hBi, hAp] at hh
  exact hh

/-- Each homomorphism gives a graph over the chosen projection. The whole
central factor gives one additional lift. -/
theorem prod_projection_fiber_card_ge_homs {G C : Type*}
    [Group G] [Finite G] [Group C] [Finite C] [Nontrivial C] (J : Subgroup G) :
    Nat.card (J →* C) + 1 ≤
      Nat.card {K : Subgroup (G × C) // K.map (MonoidHom.fst G C) = J} := by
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
  have hh := Nat.card_le_card_of_injective lift hlift
  let : Finite (J →* C) := Finite.of_injective (fun f : J →* C => (f : J → C)) DFunLike.coe_injective
  let : Fintype (J →* C) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hh
  exact hh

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
  let q := QuotientGroup.mk' N
  let I := {J : Subgroup (G ⧸ N) // H.map q ≤ J}
  let S := {K : Subgroup G // H ≤ K}
  let f (K : S) : I := ⟨K.val.map q, Subgroup.map_mono K.property⟩
  let g (K : Subgroup (T × C)) := K.map (MonoidHom.fst T C)
  let : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (hC.symm ▸ hp.one_lt)
  have he (J : I) : {K : S // f K = J} ≃ {K : Subgroup G // H ≤ K ∧ K.map q = J.val} :=
    { toFun := fun K => ⟨K.val.val, K.val.property, congrArg Subtype.val K.property⟩
      invFun := fun K => ⟨⟨K.val, K.property.1⟩, Subtype.ext K.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hb (J : I) : Nat.card {K : S // f K = J} ≤ Nat.card {K // g K = e J} :=
    (Nat.card_congr (he J)).trans_le ((central_prime_quotient_fiber_bound_of_prime_part H N hN J.val hp hcard).trans
      ((Nat.add_le_add_right (hmodel J) 1).trans (prod_projection_fiber_card_ge_homs (C := C) (e J))))
  classical
  let k (J : I) : {K : S // f K = J} ↪ {K // g K = e J} := by
    let : Fintype {K : S // f K = J} := Fintype.ofFinite _
    let : Fintype {K // g K = e J} := Fintype.ofFinite _
    apply Classical.choice
    apply Function.Embedding.nonempty_of_card_le
    exact (Nat.card_eq_fintype_card.symm.trans_le (hb J)).trans_eq Nat.card_eq_fintype_card
  have hc := Finite.card_le_of_embedding ((Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans
    ((e.sigmaMap k).trans (Equiv.sigmaFiberEquiv g).toEmbedding))
  refine ⟨?_, hc⟩
  have hrel : H.relIndex N = p := by
    rw [← Subgroup.inf_relIndex_right, disjoint_iff.mp hdisj, Subgroup.relIndex_bot_left, hcard]
  have hidx := quotient_relIndex_mul N (show H ≤ ⊤ from le_top)
  rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N), Subgroup.relIndex_top_right,
    Subgroup.relIndex_top_right, Subgroup.relIndex_top_left, mul_one, hrel] at hidx
  rw [Nat.card_prod, hi, hC, hidx]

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

end LeftToSolve.MO242299
