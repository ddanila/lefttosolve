import DiagonalScalarComparison

namespace LeftToSolve.MO242299

open scoped commutatorElement

/-- One interval embedding bounds the relative scalar cocycles in
every prime characteristic, for characters of the shared acting group. -/
def HasScalarCocycleComparisonFor
    {G A : Type} [Group G] [Finite G] [Group A] (primes : Set ℕ) (H : Subgroup G) (φ : G →* A) : Prop :=
  ∃ (D : Type) (_ : Group D) (_ : Finite D) (ψ : D →* A),
    Nat.card D = H.index ∧
      ∃ e : {K : Subgroup G // H ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = H.relIndex K.val ∧ (e K).map ψ = K.val.map φ ∧
          ∀ (s : ℕ) [Fact s.Prime], s ∈ primes → ∀ τ : A →* ZMod s ≃ₗ[ZMod s] ZMod s,
            Nat.card (RelativeCocycles (H.subgroupOf K.val) ((τ.comp φ).comp K.val.subtype)) ≤
              Nat.card (RelativeCocycles (⊥ : Subgroup (e K)) ((τ.comp ψ).comp (e K).subtype))

abbrev HasMultiPrimeCocycleComparison
    {G A : Type} [Group G] [Finite G] [Group A] (H : Subgroup G) (φ : G →* A) : Prop :=
  HasScalarCocycleComparisonFor Set.univ H φ

private theorem scalar_semidirect_kernel_card
    {D : Type*} [Group D] {p : ℕ} [Fact p.Prime] (σ : D →* ZMod p ≃ₗ[ZMod p] ZMod p) :
    let E := Multiplicative (ZMod p) ⋊[linearActionMulAut σ] D
    let r : E →* D := SemidirectProduct.rightHom
    Nat.card r.ker = p := by
  let C := Multiplicative (ZMod p)
  let E := C ⋊[linearActionMulAut σ] D
  let r : E →* D := SemidirectProduct.rightHom
  let m : r.ker ≃ C :=
    { toFun := fun x => x.val.left
      invFun := fun c => ⟨SemidirectProduct.inl c, rfl⟩
      left_inv := fun x => Subtype.ext (SemidirectProduct.ext rfl (show 1 = x.val.right from x.property.symm))
      right_inv := fun _ => rfl }
  exact (Nat.card_congr m).trans (Nat.card_zmod p)

/-- The prime-layer embedding chosen in characteristic p also preserves
the bounds in every other prime characteristic. The source and model
kernels contribute no cocycles in those characteristics. -/
theorem scalar_cocycle_comparison_for_lift_avoided_layer
    {G A : Type} [Group G] [Finite G] [Group A] {p : ℕ} [Fact p.Prime]
    {primes : Set ℕ} (hpMem : p ∈ primes) (H N : Subgroup G) [N.Normal] (hN : Nat.card N = p) (havoid : ¬ N ≤ H)
    (φ : (G ⧸ N) →* A) (χ : A →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hχ : linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN)) = χ.comp φ)
    (hm : HasScalarCocycleComparisonFor primes (H.map (QuotientGroup.mk' N)) φ) :
    HasScalarCocycleComparisonFor primes H (φ.comp (QuotientGroup.mk' N)) := by
  let q := QuotientGroup.mk' N
  let B := H.map q
  obtain ⟨D, _, _, ψ, hD, e, he⟩ := hm
  let σ := χ.comp ψ
  let E := Multiplicative (ZMod p) ⋊[linearActionMulAut σ] D
  let r : E →* D := SemidirectProduct.rightHom
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨hE, i, hi⟩ := lift_prime_embedding_of_cocycle_bounds H N hN havoid φ ψ σ hD e
    (fun J => (he J).1) (fun J => (he J).2.1) (fun J τ => (he J).2.2 p hpMem τ)
    (by
      intro J
      refine (prime_avoiding_fiber_card_le_scalar_cocycles H N hN J.val J.property).trans ?_
      rw [hχ]
      exact (he J).2.2 p hpMem χ)
    (by
      intro J τ h
      rw [hχ] at h
      apply MonoidHom.ext
      intro x
      have hm : ψ x.val ∈ J.val.map φ := (he J).2.1 ▸ ⟨x.val, x.property, rfl⟩
      obtain ⟨y, hy, hxy⟩ := hm
      change χ (ψ x.val) = τ (ψ x.val)
      rw [← hxy]
      exact DFunLike.congr_fun h (⟨y, hy⟩ : J.val))
  refine ⟨E, inferInstance, inferInstance, ψ.comp r, hE, i, ?_⟩
  intro K
  refine ⟨(hi K).1, (hi K).2.1, ?_⟩
  intro s _ hsMem τ
  by_cases hsp : s = p
  · subst s
    exact (hi K).2.2.2 τ
  let J : {J : Subgroup (G ⧸ N) // B ≤ J} := ⟨K.val.map q, Subgroup.map_mono K.property⟩
  have hn : ¬ s ∣ p := fun h =>
    ((Nat.dvd_prime (Fact.out : p.Prime)).mp h).elim ((Fact.out : s.Prime).ne_one) hsp
  have hq : ¬ s ∣ Nat.card q.ker := by
    rw [show q.ker = N from QuotientGroup.ker_mk' N, hN]
    exact hn
  have hr : ¬ s ∣ Nat.card r.ker := by
    rw [show Nat.card r.ker = p from scalar_semidirect_kernel_card σ]
    exact hn
  have hs := relative_cocycles_card_eq_subgroupMap_of_coprime_kernel H K.val K.property q (τ.comp φ) hq
  have ht := relative_cocycles_card_eq_subgroupMap_of_coprime_kernel ⊥ (i K) bot_le r (τ.comp ψ) hr
  dsimp only at hs ht
  simp only [Subgroup.map_bot, Subgroup.bot_subgroupOf] at ht
  have hproj : (i K).map r = e J := (hi K).2.2.1
  rw [hproj] at ht
  exact hs.trans_le (((he J).2.2 s hsMem τ).trans_eq ht.symm)

/-- Quotienting a normal bottom realizes the initial comparison in
every characteristic whenever the acting map kills that bottom. -/
theorem scalar_cocycle_comparison_for_of_normal
    {G A : Type} [Group G] [Finite G] [Group A] (primes : Set ℕ)
    (H : Subgroup G) [H.Normal]
    (φ : G →* A) (hφ : H ≤ φ.ker) :
    HasScalarCocycleComparisonFor primes H φ := by
  let q := QuotientGroup.mk' H
  let ψ := QuotientGroup.lift H φ hφ
  let e : {K : Subgroup G // H ≤ K} ↪ Subgroup (G ⧸ H) :=
    ⟨fun K => K.val.map q, by
      intro K L h
      have hh := congrArg (Subgroup.comap q) h
      apply Subtype.ext
      simpa only [q, QuotientGroup.comap_map_mk', sup_eq_right.mpr K.property,
        sup_eq_right.mpr L.property] using hh⟩
  refine ⟨G ⧸ H, inferInstance, inferInstance, ψ, rfl, e, ?_⟩
  intro K
  refine ⟨?_, ?_, ?_⟩
  · change Nat.card (K.val.map q) = _
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  · change (K.val.map q).map ψ = _
    rw [Subgroup.map_map]
    rfl
  · intro s _ _ τ
    exact (relative_cocycles_card_eq_of_normal_bottom H K.val (τ.comp ψ)).le

/-- A contained kernel can be removed in every characteristic without
changing the acting images or the cocycle bounds. -/
theorem scalar_cocycle_comparison_for_of_surjective_map
    {G Q A : Type} [Group G] [Finite G] [Group Q] [Finite Q] [Group A]
    {primes : Set ℕ} (H : Subgroup G) (q : G →* Q) (hq : Function.Surjective q)
    (hk : q.ker ≤ H) (φ : Q →* A)
    (hm : HasScalarCocycleComparisonFor primes (H.map q) φ) :
    HasScalarCocycleComparisonFor primes H (φ.comp q) := by
  let B := H.map q
  obtain ⟨D, _, _, ψ, hD, e, he⟩ := hm
  let k : {K : Subgroup G // H ≤ K} ↪ {J : Subgroup Q // B ≤ J} :=
    ⟨fun K => ⟨K.val.map q, Subgroup.map_mono K.property⟩, by
      intro K L h
      have hh := congrArg (fun J : {J : Subgroup Q // B ≤ J} => J.val.comap q) h
      change Subgroup.comap q (K.val.map q) = Subgroup.comap q (L.val.map q) at hh
      apply Subtype.ext
      simpa only [Subgroup.comap_map_eq, sup_eq_left.mpr (hk.trans K.property),
        sup_eq_left.mpr (hk.trans L.property)] using hh⟩
  refine ⟨D, inferInstance, inferInstance, ψ, hD.trans (H.index_map_eq hq hk),
    k.trans e, ?_⟩
  intro K
  refine ⟨(he (k K)).1.trans ?_, (he (k K)).2.1.trans (Subgroup.map_map _ _ _), ?_⟩
  · change B.relIndex (K.val.map q) = _
    rw [Subgroup.relIndex_map_map, sup_eq_left.mpr hk, sup_eq_left.mpr (hk.trans K.property)]
  · intro s _ hsMem τ
    let J := (k K).val
    let f : K.val →* J := q.subgroupMap K.val
    have hker : f.ker ≤ H.subgroupOf K.val := fun x hx =>
      hk (show q x.val = 1 from congrArg Subtype.val (show f x = 1 from hx))
    have hmap : (H.subgroupOf K.val).map f = B.subgroupOf J := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, hx, rfl⟩
      · rintro ⟨x, hx, heq⟩
        exact ⟨⟨x, K.property hx⟩, hx, Subtype.ext heq⟩
    have hh := relative_cocycles_card_eq_of_surjective_of_kernel_le (H.subgroupOf K.val)
      f (q.subgroupMap_surjective K.val) hker ((τ.comp φ).comp J.subtype)
    rw [hmap] at hh
    exact hh.le.trans ((he (k K)).2.2 s hsMem τ)

theorem scalar_cocycle_comparison_for_of_contained_kernel
    {G A : Type} [Group G] [Finite G] [Group A]
    {primes : Set ℕ} (H N : Subgroup G) [N.Normal] (hN : N ≤ H) (φ : (G ⧸ N) →* A)
    (hm : HasScalarCocycleComparisonFor primes (H.map (QuotientGroup.mk' N)) φ) :
    HasScalarCocycleComparisonFor primes H (φ.comp (QuotientGroup.mk' N)) :=
  scalar_cocycle_comparison_for_of_surjective_map H (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) ((QuotientGroup.ker_mk' N).symm ▸ hN) φ hm

theorem multi_prime_cocycle_comparison_lift_avoided_layer
    {G A : Type} [Group G] [Finite G] [Group A] {p : ℕ} [Fact p.Prime]
    (H N : Subgroup G) [N.Normal] (hN : Nat.card N = p) (havoid : ¬ N ≤ H)
    (φ : (G ⧸ N) →* A) (χ : A →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hχ : linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN)) = χ.comp φ)
    (hm : HasMultiPrimeCocycleComparison (H.map (QuotientGroup.mk' N)) φ) :
    HasMultiPrimeCocycleComparison H (φ.comp (QuotientGroup.mk' N)) :=
  scalar_cocycle_comparison_for_lift_avoided_layer (Set.mem_univ p) H N hN havoid φ χ hχ hm

theorem multi_prime_cocycle_comparison_of_normal
    {G A : Type} [Group G] [Finite G] [Group A] (H : Subgroup G) [H.Normal]
    (φ : G →* A) (hφ : H ≤ φ.ker) :
    HasMultiPrimeCocycleComparison H φ :=
  scalar_cocycle_comparison_for_of_normal Set.univ H φ hφ

theorem multi_prime_cocycle_comparison_of_contained_kernel
    {G A : Type} [Group G] [Finite G] [Group A]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ H) (φ : (G ⧸ N) →* A)
    (hm : HasMultiPrimeCocycleComparison (H.map (QuotientGroup.mk' N)) φ) :
    HasMultiPrimeCocycleComparison H (φ.comp (QuotientGroup.mk' N)) :=
  scalar_cocycle_comparison_for_of_contained_kernel H N hN φ hm

/-- A central kernel can be removed one prime at a time when the
acting map already factors through the quotient by the whole kernel. -/
theorem scalar_cocycle_comparison_for_lift_central_kernel
    {G A : Type} [Group G] [Finite G] [Group A] (primes : Set ℕ)
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card N → p ∈ primes)
    (φ : (G ⧸ N) →* A)
    (hm : HasScalarCocycleComparisonFor primes (H.map (QuotientGroup.mk' N)) φ) :
    HasScalarCocycleComparisonFor primes H (φ.comp (QuotientGroup.mk' N)) := by
  suffices hall : ∀ (n : ℕ) {E : Type} [Group E] [Finite E] (B N : Subgroup E) [N.Normal],
      Nat.card N = n → N ≤ Subgroup.center E →
      (∀ p : ℕ, p.Prime → p ∣ Nat.card N → p ∈ primes) →
      ∀ φ : (E ⧸ N) →* A, HasScalarCocycleComparisonFor primes (B.map (QuotientGroup.mk' N)) φ →
        HasScalarCocycleComparisonFor primes B (φ.comp (QuotientGroup.mk' N)) from
    hall (Nat.card N) H N rfl hN hprimes φ hm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ B N _ hn hc hpMem φ hm
    by_cases hbot : N = ⊥
    · exact scalar_cocycle_comparison_for_of_contained_kernel B N (hbot ▸ bot_le) φ hm
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (fun h => hbot (Subgroup.card_eq_one.mp h))
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
    let L := Subgroup.zpowers z.val
    have hLN : L ≤ N := Subgroup.zpowers_le.mpr z.property
    have hLc : L ≤ Subgroup.center E := hLN.trans hc
    let : L.Normal := by
      constructor
      intro x hx g
      rw [Subgroup.mem_center_iff.mp (hLc hx) g, mul_inv_cancel_right]
      exact hx
    have hL : Nat.card L = p :=
      (Nat.card_zpowers z.val).trans ((orderOf_injective N.subtype N.subtype_injective z).trans hz)
    let q := QuotientGroup.mk' L
    let M := N.map q
    let : M.Normal := Subgroup.Normal.map ‹N.Normal› q (QuotientGroup.mk'_surjective L)
    have hMc : M ≤ Subgroup.center (E ⧸ L) := by
      rintro _ ⟨x, hx, rfl⟩
      apply Subgroup.mem_center_iff.mpr
      intro g
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective L g
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hc hx) y]
    have hmul : p * Nat.card M = Nat.card N := by
      let f := q.comp N.subtype
      have hker : f.ker = L.subgroupOf N := by
        change (QuotientGroup.mk' L).ker.comap N.subtype = _
        rw [QuotientGroup.ker_mk']
        rfl
      have hrange : f.range = M := by rw [MonoidHom.range_comp, Subgroup.range_subtype]
      have hcard : Nat.card (L.subgroupOf N) = p :=
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLN).toEquiv).trans hL
      rw [← hcard, ← hker, ← hrange, ← Subgroup.index_ker, Subgroup.card_mul_index]
    have hlt : Nat.card M < n :=
      hn ▸ hmul ▸ lt_mul_of_one_lt_left Nat.card_pos hp.one_lt
    let e := QuotientGroup.quotientQuotientEquivQuotient L N hLN
    let r := QuotientGroup.mk' M
    have he : ((B.map q).map r).map e.toMonoidHom = B.map (QuotientGroup.mk' N) := by
      rw [Subgroup.map_map, Subgroup.map_map]
      congr 1
    let ψ := φ.comp e.toMonoidHom
    have hm' : HasScalarCocycleComparisonFor primes ((B.map q).map r) ψ :=
      scalar_cocycle_comparison_for_of_surjective_map _ e.toMonoidHom e.surjective
        (by rw [e.toMonoidHom.ker_eq_bot_iff.mpr e.injective]; exact bot_le) φ (he.symm ▸ hm)
    have hrec : HasScalarCocycleComparisonFor primes (B.map q) (ψ.comp r) :=
      ih _ hlt (B.map q) M rfl hMc
        (fun s hs hd => hpMem s hs (hd.trans (hmul.symm ▸ dvd_mul_left _ _))) ψ hm'
    change HasScalarCocycleComparisonFor primes B ((ψ.comp r).comp q)
    by_cases hLB : L ≤ B
    · exact scalar_cocycle_comparison_for_of_contained_kernel B L hLB _ hrec
    · have hact : linearizeZModAction p
          (quotientConjAction (primeCyclicQuotientExtension L hp hL)) =
            (1 : A →* ZMod p ≃ₗ[ZMod p] ZMod p).comp (ψ.comp r) := by
        let S := primeCyclicQuotientExtension L hp hL
        have hcentral : S.rightHom.ker ≤ Subgroup.center E := by
          change (QuotientGroup.mk' L).ker ≤ Subgroup.center E
          rw [QuotientGroup.ker_mk']
          exact hLc
        have hh := (quotientConjAction_eq_one_iff_central S).mpr hcentral
        apply MonoidHom.ext
        intro x
        apply (linearizeZModAction_eq_one _ x).mpr
        rw [hh]
        rfl
      exact scalar_cocycle_comparison_for_lift_avoided_layer (hpMem p hp hd) B L hL hLB _ 1 hact hrec

/-- The upper central series can be peeled off while retaining the
bounds for every selected character of a fixed acting quotient. -/
theorem scalar_cocycle_comparison_for_lift_upper_central_series
    {G A : Type} [Group G] [Finite G] [Group A] (primes : Set ℕ) (H : Subgroup G) (n : ℕ)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.card (Subgroup.upperCentralSeries G n) → p ∈ primes)
    (φ : (G ⧸ Subgroup.upperCentralSeries G n) →* A)
    (hm : HasScalarCocycleComparisonFor primes
      (H.map (QuotientGroup.mk' (Subgroup.upperCentralSeries G n))) φ) :
    HasScalarCocycleComparisonFor primes H
      (φ.comp (QuotientGroup.mk' (Subgroup.upperCentralSeries G n))) := by
  induction n with
  | zero =>
    exact scalar_cocycle_comparison_for_of_contained_kernel H _ (by
      rw [Subgroup.upperCentralSeries_zero]; exact bot_le) φ hm
  | succ n ih =>
    let U := Subgroup.upperCentralSeries G n
    let V := Subgroup.upperCentralSeries G (n + 1)
    have hUV : U ≤ V := Subgroup.upperCentralSeries_mono G (Nat.le_succ n)
    let q := QuotientGroup.mk' U
    let W := V.map q
    let : W.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective U)
    have hW : W ≤ Subgroup.center (G ⧸ U) := by
      rintro _ ⟨x, hx, rfl⟩
      apply Subgroup.mem_center_iff.mpr
      intro g
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective U g
      have hh := Subgroup.mem_upperCentralSeries_succ_iff.mp hx y
      have hc : q ⁅x, y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hh
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hc
      exact hc.symm
    let e := QuotientGroup.quotientQuotientEquivQuotient U V hUV
    let r := QuotientGroup.mk' W
    let ψ := φ.comp e.toMonoidHom
    have he : ((H.map q).map r).map e.toMonoidHom = H.map (QuotientGroup.mk' V) := by
      rw [Subgroup.map_map, Subgroup.map_map]
      congr 1
    have hm' : HasScalarCocycleComparisonFor primes ((H.map q).map r) ψ :=
      scalar_cocycle_comparison_for_of_surjective_map _ e.toMonoidHom e.surjective
        (by rw [e.toMonoidHom.ker_eq_bot_iff.mpr e.injective]; exact bot_le) φ (he.symm ▸ hm)
    have hpW (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.card W) : p ∈ primes :=
      hprimes p hp (hd.trans (Subgroup.card_dvd_of_surjective (q.subgroupMap V) (q.subgroupMap_surjective V)))
    have hpU (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.card U) : p ∈ primes :=
      hprimes p hp (hd.trans (Subgroup.card_dvd_of_le hUV))
    exact ih hpU (ψ.comp r)
      (scalar_cocycle_comparison_for_lift_central_kernel primes (H.map q) W hW hpW ψ hm')

/-- A tower where the prime-order layers carry characters of a common
acting group. The layer prime itself may change at each step. -/
def HasMultiPrimeCocycleTower {A : Type} [Group A]
    {G : Type} [Group G] [Finite G] : ℕ → Subgroup G → (G →* A) → Prop
  | 0, H, φ => H.Normal ∧ H ≤ φ.ker
  | n + 1, H, φ => ∃ (N : Subgroup G) (_ : N.Normal) (ψ : (G ⧸ N) →* A),
      ψ.comp (QuotientGroup.mk' N) = φ ∧
        (N ≤ H ∨ ∃ (p : ℕ) (_ : Fact p.Prime) (hN : Nat.card N = p)
          (χ : A →* ZMod p ≃ₗ[ZMod p] ZMod p),
          linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN)) =
            χ.comp ψ) ∧
        HasMultiPrimeCocycleTower n (H.map (QuotientGroup.mk' N)) ψ

theorem multi_prime_cocycle_comparison_of_tower {A : Type} [Group A] (n : ℕ)
    {G : Type} [Group G] [Finite G] (H : Subgroup G) (φ : G →* A)
    (ht : HasMultiPrimeCocycleTower n H φ) : HasMultiPrimeCocycleComparison H φ := by
  induction n generalizing G with
  | zero =>
    let : H.Normal := ht.1
    exact multi_prime_cocycle_comparison_of_normal H φ ht.2
  | succ n ih =>
    obtain ⟨N, _, ψ, rfl, hstep, hrest⟩ := ht
    have hm := ih (H.map (QuotientGroup.mk' N)) ψ hrest
    by_cases hN : N ≤ H
    · exact multi_prime_cocycle_comparison_of_contained_kernel H N hN ψ hm
    · obtain ⟨p, _, hcard, χ, hχ⟩ := hstep.resolve_left hN
      exact multi_prime_cocycle_comparison_lift_avoided_layer H N hcard hN ψ χ hχ hm

theorem multi_prime_tower_subgroup_comparison {A : Type} [Group A] (n : ℕ)
    {G : Type} [Group G] [Finite G] (H : Subgroup G) (φ : G →* A)
    (ht : HasMultiPrimeCocycleTower n H φ) :
    ∃ (D : Type) (_ : Group D), Nat.card D = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D) := by
  obtain ⟨D, _, _, _, hcard, e, _⟩ := multi_prime_cocycle_comparison_of_tower n H φ ht
  exact ⟨D, inferInstance, hcard, Finite.card_le_of_embedding e⟩


/-- A noncentral prime-order normal subgroup is killed by scalar
characters in every characteristic. -/
theorem noncentral_prime_subgroup_le_scalar_ker
    {G : Type*} [Group G] [Finite G] {p s : ℕ} [Fact s.Prime]
    (N : Subgroup G) [N.Normal] (hp : p.Prime) (hN : Nat.card N = p)
    (hnc : ¬ N ≤ Subgroup.center G) (ρ : G →* ZMod s ≃ₗ[ZMod s] ZMod s) :
    N ≤ ρ.ker := by
  let : IsCyclic ρ.range := prime_scalar_image_isCyclic ρ
  let : CommGroup ρ.range := IsCyclic.commGroup
  have hmin (M : Subgroup G) (_ : M.Normal) (hMN : M ≤ N) : M = ⊥ ∨ M = N := by
    have hd := Subgroup.card_dvd_of_le hMN
    rw [hN] at hd
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact Or.inl (Subgroup.card_eq_one.mp h)
    · exact Or.inr (Subgroup.eq_of_le_of_card_ge hMN (hN.trans h.symm).le)
  have hk := minimal_normal_subgroup_le_ker_of_noncentral N hmin hnc ρ.rangeRestrict
  intro x hx
  exact congrArg Subtype.val (show ρ.rangeRestrict x = 1 from hk hx)

/-- A prime-order subgroup is invisible to scalar characters whose
field unit order is prime to the subgroup order. -/
theorem prime_subgroup_le_scalar_ker_if_not_dvd_units
    {G : Type*} [Group G] {p s : ℕ} [Fact s.Prime] (N : Subgroup G)
    (hp : p.Prime) (hN : Nat.card N = p) (hps : ¬ p ∣ s - 1)
    (ρ : G →* ZMod s ≃ₗ[ZMod s] ZMod s) : N ≤ ρ.ker := by
  let θ := ρ.comp N.subtype
  have hd : Nat.card θ.range ∣ p := by
    calc
      _ ∣ Nat.card N := by rw [← Subgroup.index_ker]; exact θ.ker.index_dvd_card
      _ ∣ p := hN.dvd
  have hcard : Nat.card θ.range = 1 := by
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact h
    · exact (hps (h ▸ prime_scalar_image_dvd_units θ)).elim
  have hs := (Nat.card_eq_one_iff_unique.mp hcard).1
  intro x hx
  exact congrArg Subtype.val (hs.elim (θ.rangeRestrict ⟨x, hx⟩) 1)

/-- The chosen characteristics include the prime of every avoided
layer. A layer's action kills the projected bottom, and its kernel
is invisible to the chosen scalar characters. -/
def HasCharacterCompatiblePrimeTower (primes : Set ℕ) {G : Type} [Group G] [Finite G] :
    ℕ → Subgroup G → Prop
  | 0, H => H.Normal
  | n + 1, H => ∃ (N : Subgroup G) (_ : N.Normal),
      (N ≤ H ∨ ∃ (p : ℕ) (_ : Fact p.Prime) (hN : Nat.card N = p),
        p ∈ primes ∧
          H.map (QuotientGroup.mk' N) ≤
            (linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))).ker ∧
          (¬ N ≤ Subgroup.center G ∨ ∀ s ∈ primes, s.Prime → ¬ p ∣ s - 1)) ∧
        HasCharacterCompatiblePrimeTower primes n (H.map (QuotientGroup.mk' N))

/-- The terminal quotient supplies the acting group for every
character relevant to a compatible tower. In particular a central
layer is allowed if its prime cannot appear in the relevant unit groups. -/
theorem scalar_cocycle_comparison_for_of_compatible_tower
    (primes : Set ℕ) (n : ℕ) {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (ht : HasCharacterCompatiblePrimeTower primes n H) :
    ∃ (A : Type) (_ : Group A) (φ : G →* A), HasScalarCocycleComparisonFor primes H φ ∧
      ∀ (s : ℕ) [Fact s.Prime], s ∈ primes → ∀ ρ : G →* ZMod s ≃ₗ[ZMod s] ZMod s,
        H ≤ ρ.ker → ∃ χ : A →* ZMod s ≃ₗ[ZMod s] ZMod s, ρ = χ.comp φ := by
  induction n generalizing G with
  | zero =>
    let : H.Normal := ht
    let q := QuotientGroup.mk' H
    exact ⟨G ⧸ H, inferInstance, q, scalar_cocycle_comparison_for_of_normal primes H q
      (QuotientGroup.ker_mk' H).ge, fun _ _ _ ρ hρ => ⟨QuotientGroup.lift H ρ hρ, rfl⟩⟩
  | succ n ih =>
    obtain ⟨N, _, hstep, hrest⟩ := ht
    let q := QuotientGroup.mk' N
    let B := H.map q
    obtain ⟨A, _, ψ, hm, huniv⟩ := ih B hrest
    refine ⟨A, inferInstance, ψ.comp q, ?_, ?_⟩
    · by_cases hN : N ≤ H
      · exact scalar_cocycle_comparison_for_of_contained_kernel H N hN ψ hm
      obtain ⟨p, _, hcard, hpMem, hρ, _⟩ := hstep.resolve_left hN
      obtain ⟨χ, hχ⟩ := huniv p hpMem _ hρ
      exact scalar_cocycle_comparison_for_lift_avoided_layer hpMem H N hcard hN ψ χ hχ hm
    · intro s _ hsMem ρ hρ
      have hker : N ≤ ρ.ker := by
        rcases hstep with hN | ⟨p, _, hcard, _, _, hnc | hsmall⟩
        · exact hN.trans hρ
        · exact noncentral_prime_subgroup_le_scalar_ker N Fact.out hcard hnc ρ
        · exact prime_subgroup_le_scalar_ker_if_not_dvd_units N Fact.out hcard (hsmall s hsMem Fact.out) ρ
      let τ := QuotientGroup.lift N ρ hker
      have hτ : B ≤ τ.ker := by
        rintro _ ⟨x, hx, rfl⟩
        exact hρ hx
      obtain ⟨χ, hχ⟩ := huniv s hsMem τ hτ
      refine ⟨χ, ?_⟩
      change ρ = (χ.comp ψ).comp q
      rw [← hχ]
      rfl

theorem character_compatible_tower_subgroup_comparison
    (primes : Set ℕ) (n : ℕ) {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (ht : HasCharacterCompatiblePrimeTower primes n H) :
    ∃ (D : Type) (_ : Group D), Nat.card D = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D) := by
  obtain ⟨_, _, _, ⟨D, _, _, _, hcard, e, _⟩, _⟩ := scalar_cocycle_comparison_for_of_compatible_tower primes n H ht
  exact ⟨D, inferInstance, hcard, Finite.card_le_of_embedding e⟩

/-- The non-contained kernels have a chosen prime order and are
invisible to the relevant scalar characters. No hypothesis about the
bottom action is imposed here. -/
def HasPrimeTowerWithInvisibleKernels (primes : Set ℕ) {G : Type} [Group G] :
    ℕ → Subgroup G → Prop
  | 0, H => H.Normal
  | n + 1, H => ∃ (N : Subgroup G) (_ : N.Normal),
      (N ≤ H ∨ ∃ p : ℕ, p.Prime ∧ Nat.card N = p ∧ p ∈ primes ∧
        (¬ N ≤ Subgroup.center G ∨ ∀ s ∈ primes, s.Prime → ¬ p ∣ s - 1)) ∧
      HasPrimeTowerWithInvisibleKernels primes n (H.map (QuotientGroup.mk' N))

/-- The prime divisors of the index determine whether all the layer
actions of a minimally transitive solvable tower kill the bottom. -/
theorem character_compatible_tower_of_solvable_index
    (primes : Set ℕ) (n : ℕ) {G : Type} [Group G] [Finite G] [Group.IsSolvable G] (H : Subgroup G)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    (hindex : ∀ p r : ℕ, p.Prime → r.Prime → p ∣ H.index → r ∣ H.index → ¬ r * r ∣ p - 1)
    (ht : HasPrimeTowerWithInvisibleKernels primes n H) :
    HasCharacterCompatiblePrimeTower primes n H := by
  induction n generalizing G with
  | zero => exact ht
  | succ n ih =>
    obtain ⟨N, _, hstep, hrest⟩ := ht
    let q := QuotientGroup.mk' N
    let B := H.map q
    have hq := QuotientGroup.mk'_surjective N
    have hminB := minimally_transitive_map_of_surjective H q hq hmin
    have hdiv : B.index ∣ H.index := H.index_map_dvd hq
    have hindexB (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hpB : p ∣ B.index) (hrB : r ∣ B.index) :
        ¬ r * r ∣ p - 1 := hindex p r hp hr (hpB.trans hdiv) (hrB.trans hdiv)
    refine ⟨N, inferInstance, ?_, ih B hminB hindexB hrest⟩
    rcases hstep with hN | ⟨p, hp, hcard, hpMem, hvisible⟩
    · exact Or.inl hN
    · let : Fact p.Prime := ⟨hp⟩
      let ρ := linearizeZModAction p
        (quotientConjAction (primeCyclicQuotientExtension N hp hcard))
      have hpG : p ∣ Nat.card G := hcard ▸ N.card_subgroup_dvd_card
      have hpH := prime_dvd_index_of_minimally_transitive_solvable H hmin hp hpG
      have hρ : B ≤ ρ.ker := minimally_transitive_bottom_le_squarefree_scalar_ker B hminB ρ
        (squarefree_scalar_image_of_index B hminB
          (fun r hr hd => hindex p r hp hr hpH (hd.trans hdiv)) ρ)
      exact Or.inr ⟨p, inferInstance, hcard, hpMem, hρ, hvisible⟩

/-- At a two-prime index, only the square of the smaller prime can
obstruct the condition on the scalar images. Central layers of the
larger prime always satisfy the invisibility requirement. -/
theorem solvable_two_prime_compatible_tower_subgroup_comparison
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hs : ¬ p * p ∣ q - 1)
    (n : ℕ) {G : Type} [Group G] [Finite G] [Group.IsSolvable G] (H : Subgroup G)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    {a b : ℕ} (hindex : H.index = p ^ a * q ^ b)
    (ht : HasPrimeTowerWithInvisibleKernels ({p, q} : Set ℕ) n H) :
    ∃ (D : Type) (_ : Group D), Nat.card D = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D) := by
  apply character_compatible_tower_subgroup_comparison ({p, q} : Set ℕ) n H
  refine character_compatible_tower_of_solvable_index ({p, q} : Set ℕ) n H hmin ?_ ht
  have hdiv (r : ℕ) (hr : r.Prime) (hd : r ∣ H.index) : r = p ∨ r = q := by
    rw [hindex] at hd
    exact (hr.dvd_mul.mp hd).imp (Nat.prime_eq_prime_of_dvd_pow hr hp) (Nat.prime_eq_prime_of_dvd_pow hr hq)
  intro r s hr hs' hrd hsd
  by_cases h : r ≤ s
  · intro hd
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) ((dvd_mul_right s s).trans hd)
    have hrpos := hr.pos
    omega
  · have hrq : r = q := (hdiv r hr hrd).resolve_left (fun he => by
      rcases hdiv s hs' hsd with hg | hg <;> omega)
    have hsp : s = p := (hdiv s hs' hsd).resolve_right (fun he => by omega)
    simpa only [hrq, hsp] using hs

/-- A sequence of quotients by contained kernels or noncentral
prime-order kernels, ending at a normal bottom. -/
def HasNoncentralPrimeTowerToNormal {G : Type} [Group G] : ℕ → Subgroup G → Prop
  | 0, H => H.Normal
  | n + 1, H => ∃ (N : Subgroup G) (_ : N.Normal),
      (N ≤ H ∨ ∃ p : ℕ, p.Prime ∧ Nat.card N = p ∧ ¬ N ≤ Subgroup.center G) ∧
        HasNoncentralPrimeTowerToNormal n (H.map (QuotientGroup.mk' N))

/-- For solvable minimally transitive towers with noncentral prime
layers, the terminal quotient automatically carries every scalar
character killing the bottom. A squarefreeness condition involving
only the primes of the interval index supplies bottom-triviality. -/
theorem multi_prime_cocycle_comparison_of_noncentral_tower
    (n : ℕ) {G : Type} [Group G] [Finite G] [Group.IsSolvable G] (H : Subgroup G)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    (hindex : ∀ p r : ℕ, p.Prime → r.Prime → p ∣ H.index → r ∣ H.index → ¬ r * r ∣ p - 1)
    (ht : HasNoncentralPrimeTowerToNormal n H) :
    ∃ (A : Type) (_ : Group A) (φ : G →* A), HasMultiPrimeCocycleComparison H φ ∧
      ∀ (s : ℕ) [Fact s.Prime] (ρ : G →* ZMod s ≃ₗ[ZMod s] ZMod s), H ≤ ρ.ker →
        ∃ χ : A →* ZMod s ≃ₗ[ZMod s] ZMod s, ρ = χ.comp φ := by
  have ht₀ : HasPrimeTowerWithInvisibleKernels Set.univ n H := by
    induction n generalizing G with
    | zero => exact ht
    | succ n ih =>
      obtain ⟨N, _, hstep, hrest⟩ := ht
      let q := QuotientGroup.mk' N
      let B := H.map q
      have hq := QuotientGroup.mk'_surjective N
      have hminB := minimally_transitive_map_of_surjective H q hq hmin
      have hdiv : B.index ∣ H.index := H.index_map_dvd hq
      refine ⟨N, inferInstance, ?_, ih B hminB
        (fun p r hp hr hpB hrB => hindex p r hp hr (hpB.trans hdiv) (hrB.trans hdiv)) hrest⟩
      rcases hstep with hN | ⟨p, hp, hcard, hnc⟩
      · exact Or.inl hN
      · exact Or.inr ⟨p, hp, hcard, Set.mem_univ _, Or.inl hnc⟩
  have ht' := character_compatible_tower_of_solvable_index Set.univ n H hmin hindex ht₀
  obtain ⟨A, _, φ, hm, hu⟩ := scalar_cocycle_comparison_for_of_compatible_tower Set.univ n H ht'
  exact ⟨A, inferInstance, φ, hm, fun s _ ρ hρ => hu s (Set.mem_univ _) ρ hρ⟩

theorem noncentral_multi_prime_tower_subgroup_comparison
    (n : ℕ) {G : Type} [Group G] [Finite G] [Group.IsSolvable G] (H : Subgroup G)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    (hindex : ∀ p r : ℕ, p.Prime → r.Prime → p ∣ H.index → r ∣ H.index → ¬ r * r ∣ p - 1)
    (ht : HasNoncentralPrimeTowerToNormal n H) :
    ∃ (D : Type) (_ : Group D), Nat.card D = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D) := by
  obtain ⟨_, _, _, ⟨D, _, _, _, hcard, e, _⟩, _⟩ :=
    multi_prime_cocycle_comparison_of_noncentral_tower n H hmin hindex ht
  exact ⟨D, inferInstance, hcard, Finite.card_le_of_embedding e⟩


end LeftToSolve.MO242299
