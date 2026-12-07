import IntervalComparison
import RelativeCocycles

namespace LeftToSolve.MO242299

open scoped BigOperators

/-- The characters of an elementary abelian group into its prime-order
field line are its linear dual. -/
theorem elementary_prime_character_card {V : Type*} [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] :
    Nat.card (Multiplicative V →* Multiplicative (ZMod p)) = Nat.card V := by
  classical
  let D := Module.Dual (ZMod p) V
  let e₀ : (Multiplicative V →* Multiplicative (ZMod p)) ≃ (V →+ ZMod p) :=
    MonoidHom.toAdditive
  let e : (Multiplicative V →* Multiplicative (ZMod p)) ≃ D :=
    e₀.trans (AddMonoidHom.toZModLinearMapEquiv p).toEquiv
  exact (Nat.card_congr e).trans elementary_dual_card

/-- A coprime kernel is invisible to prime characters. -/
theorem prime_character_card_of_coprime_kernel {G Q : Type*} [Group G] [Group Q]
    {p : ℕ} [Fact p.Prime] (f : G →* Q) (hf : Function.Surjective f)
    (hc : p.Coprime (Nat.card f.ker)) :
    Nat.card (G →* Multiplicative (ZMod p)) = Nat.card (Q →* Multiplicative (ZMod p)) := by
  let C := Multiplicative (ZMod p)
  have hcC : Nat.card C = p := (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
  have hkill (χ : G →* C) : f.ker ≤ χ.ker := by
    intro x hx
    let ψ := χ.comp f.ker.subtype
    let y : f.ker := ⟨x, hx⟩
    have h1 := (orderOf_map_dvd ψ y).trans (orderOf_dvd_natCard y)
    have h2 := orderOf_dvd_natCard (ψ y)
    rw [hcC] at h2
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc h2 h1)
  let d (χ : G →* C) := f.liftOfSurjective hf ⟨χ, hkill χ⟩
  have hd (χ : G →* C) (x : G) : d χ (f x) = χ x := by simp [d]
  let e : (G →* C) ≃ (Q →* C) :=
    { toFun := d
      invFun := fun ψ => ψ.comp f
      left_inv := fun χ => MonoidHom.ext (hd χ)
      right_inv := fun ψ => MonoidHom.ext fun y => by
        obtain ⟨x, rfl⟩ := hf y
        exact hd (ψ.comp f) x }
  exact Nat.card_congr e

/-- A group admitting an elementary abelian quotient with coprime kernel
has as many prime characters as the prime part of its order. -/
theorem prime_character_card_of_elementary_quotient {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] (f : G →* Multiplicative V) (hf : Function.Surjective f)
    (hc : p.Coprime (Nat.card f.ker)) :
    Nat.card (G →* Multiplicative (ZMod p)) = p ^ (Nat.card G).factorization p := by
  classical
  let : Fintype V := Fintype.ofFinite _
  have hV : Nat.card V = p ^ Module.finrank (ZMod p) V := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hcard := f.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top] at hcard
  change Nat.card f.ker * Nat.card V = Nat.card G at hcard
  have hp : p.Prime := Fact.out
  have hk := hp.coprime_iff_not_dvd.mp hc
  have he : (Nat.card G).factorization p = Module.finrank (ZMod p) V := by
    rw [← hcard, Nat.factorization_mul (Nat.card_pos (α := f.ker)).ne'
      (Nat.card_pos (α := V)).ne', Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hk,
      zero_add, hV, hp.factorization_pow, Finsupp.single_eq_same]
  rw [prime_character_card_of_coprime_kernel f hf hc, elementary_prime_character_card, hV, he]

/-- For maps into an elementary abelian group, it suffices to know that
the kernel has prime-to-`p` order. -/
theorem prime_character_card_of_elementary_range {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) V] (f : G →* Multiplicative V) (hc : p.Coprime (Nat.card f.ker)) :
    Nat.card (G →* Multiplicative (ZMod p)) = p ^ (Nat.card G).factorization p := by
  let U : AddSubgroup V := f.range.toAddSubgroup
  let X := AddSubgroup.toZModSubmodule p U
  let e : f.range ≃* Multiplicative X :=
    { toFun := fun x => ⟨x.val, x.property⟩
      invFun := fun x => ⟨x.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let g := e.toMonoidHom.comp f.rangeRestrict
  have hg : Function.Surjective g := e.surjective.comp f.rangeRestrict_surjective
  have hk : g.ker = f.ker := by
    ext x
    constructor
    · intro hx
      exact congrArg Subtype.val (e.injective ((show e (f.rangeRestrict x) = 1 from hx).trans e.map_one.symm))
    · intro hx
      have hh : f.rangeRestrict x = 1 := Subtype.ext hx
      change e (f.rangeRestrict x) = 1
      rw [hh, map_one]
  exact prime_character_card_of_elementary_quotient g hg (hk.symm ▸ hc)

/-- Subgroups of a coprime-by-elementary semidirect product attain the
prime-part character bound, regardless of the action on the kernel. -/
theorem prime_character_card_of_coprime_by_elementary
    {N V : Type*} [Group N] [Finite N] [AddCommGroup V] [Finite V]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (hc : p.Coprime (Nat.card N))
    (ψ : Multiplicative V →* MulAut N) (J : Subgroup (N ⋊[ψ] Multiplicative V)) :
    Nat.card (J →* Multiplicative (ZMod p)) = p ^ (Nat.card J).factorization p := by
  let Δ := N ⋊[ψ] Multiplicative V
  let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let S := SemidirectProduct.toGroupExtension ψ
  let f := S.rightHom.comp J.subtype
  have hcard : Nat.card S.rightHom.ker = Nat.card N := by
    rw [← S.range_inl_eq_ker_rightHom]
    exact (Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv).symm
  have hdvd : Nat.card f.ker ∣ Nat.card S.rightHom.ker := by
    have hmap : f.ker.map J.subtype ≤ S.rightHom.ker := by
      exact Subgroup.map_le_iff_le_comap.mpr le_rfl
    simpa only [Subgroup.card_map_of_injective J.subtype_injective] using Subgroup.card_dvd_of_le hmap
  exact prime_character_card_of_elementary_range f (hc.coprime_dvd_right (hcard ▸ hdvd))

/-- A factor of order coprime to p contributes only the trivial character
into the cyclic group of order p. -/
theorem prime_character_card_product_of_coprime {A T : Type*} [Group A] [Group T]
    {p : ℕ} [Fact p.Prime] (hc : p.Coprime (Nat.card T)) :
    Nat.card (A × T →* Multiplicative (ZMod p)) =
      Nat.card (A →* Multiplicative (ZMod p)) := by
  have hcard : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
  have hkill (χ : A × T →* Multiplicative (ZMod p)) (t : T) : χ (1, t) = 1 := by
    let ψ := χ.comp (MonoidHom.inr A T)
    have h1 := (orderOf_map_dvd ψ t).trans (orderOf_dvd_natCard t)
    have h2 := orderOf_dvd_natCard (ψ t)
    rw [hcard] at h2
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc h2 h1)
  let e : (A × T →* Multiplicative (ZMod p)) ≃ (A →* Multiplicative (ZMod p)) :=
    { toFun := fun χ => χ.comp (MonoidHom.inl A T)
      invFun := fun ψ => ψ.comp (MonoidHom.fst A T)
      left_inv := fun χ => MonoidHom.ext fun x => by
        change χ (x.1, 1) = χ x
        rw [← mul_one (χ (x.1, 1)), ← hkill χ x.2, ← map_mul]
        congr 1
        exact Prod.ext (mul_one _) (one_mul _)
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- In a product with an elementary abelian Sylow factor, the prime
characters of every subgroup attain the prime-part count. -/
theorem prime_character_card_of_elementary_sylow_factor
    {V T : Type*} [AddCommGroup V] [Finite V] [Group T] [Finite T]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (hc : p.Coprime (Nat.card T))
    (J : Subgroup (Multiplicative V × T)) :
    Nat.card (J →* Multiplicative (ZMod p)) = p ^ (Nat.card J).factorization p := by
  classical
  have hp : p.Prime := Fact.out
  let : Fintype V := Fintype.ofFinite _
  have hV : Nat.card V = p ^ Module.finrank (ZMod p) V := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hcop : (⊥ : Subgroup (Multiplicative V)).index.Coprime (⊥ : Subgroup T).index := by
    rw [Subgroup.index_bot, Subgroup.index_bot]
    change (Nat.card V).Coprime (Nat.card T)
    rw [hV]
    exact hc.pow_left _
  have hbot : (⊥ : Subgroup (Multiplicative V)).prod (⊥ : Subgroup T) ≤ J := by
    intro x hx
    have h1 := Subgroup.mem_bot.mp hx.1
    have h2 := Subgroup.mem_bot.mp hx.2
    have he : x = (1 : Multiplicative V × T) := Prod.ext h1 h2
    exact he.symm ▸ J.one_mem
  obtain ⟨U, W, _, _, hJ⟩ := coprime_product_overgroup _ _ hcop hbot
  subst J
  let U' : AddSubgroup V := U.toAddSubgroup
  let X := AddSubgroup.toZModSubmodule p U'
  let eU : U ≃* Multiplicative X :=
    { toFun := fun u => ⟨u.val, u.property⟩
      invFun := fun u => ⟨u.val, u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let : Fintype X := Fintype.ofFinite _
  have hX : Nat.card X = p ^ Module.finrank (ZMod p) X := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hW : p.Coprime (Nat.card W) := hc.coprime_dvd_right
    (by simpa only [Subgroup.card_top] using Subgroup.card_dvd_of_le (show W ≤ ⊤ from le_top))
  have hU : Nat.card U = p ^ Module.finrank (ZMod p) X := (Nat.card_congr eU.toEquiv).trans hX
  have hpow : (Nat.card (U.prod W)).factorization p = Module.finrank (ZMod p) X := by
    rw [Nat.card_congr (Subgroup.prodEquiv U W).toEquiv, Nat.card_prod,
      Nat.factorization_mul (Nat.card_pos (α := U)).ne' (Nat.card_pos (α := W)).ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hW),
      add_zero, hU, hp.factorization_pow, Finsupp.single_eq_same]
  rw [hpow, Nat.card_congr (Subgroup.prodEquiv U W).monoidHomCongrLeftEquiv,
    prime_character_card_product_of_coprime hW,
    Nat.card_congr eU.monoidHomCongrLeftEquiv, elementary_prime_character_card, hX]

/-- A group isomorphism preserves all nonnegative weighted subgroup sums. -/
theorem weighted_subgroup_sum_mulEquiv {A D : Type*} [Group A] [Group D]
    [Fintype (Subgroup A)] [Fintype (Subgroup D)] (e : A ≃* D) (w : ℕ → ℕ) :
    (∑ K : Subgroup A, w (Nat.card K)) = ∑ L : Subgroup D, w (Nat.card L) := by
  let f := e.mapSubgroup.toEquiv
  have he (K : Subgroup A) : Nat.card (f K) = Nat.card K :=
    (Nat.card_congr (e.subgroupMap K).toEquiv).symm
  simpa only [Function.comp_apply, he] using (Equiv.sum_comp f fun L => w (Nat.card L))

open Classical in
/-- The direct product with a new prime line realizes the inactive scalar
weight exactly and increases the dimension of the elementary abelian Sylow factor by one. -/
theorem lift_inactive_repeated_prime_layer {E G V T : Type*}
    [Group E] [Group G] [Finite E] [Finite G] [AddCommGroup V] [Finite V]
    [Group T] [Finite T] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    [Fintype (Subgroup (Multiplicative V × T))]
    (hd : Disjoint B S.rightHom.ker)
    (hinactive : quotientConjAction S = 1 ∨ ∃ b ∈ B.map S.rightHom, quotientConjAction S b ≠ 1)
    (hc : p.Coprime (Nat.card T)) (hq : Nat.card (Multiplicative V × T) = (B.map S.rightHom).index)
    (w : ℕ → ℕ)
    (weight_le :
      (∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        (w (p * (B.map S.rightHom).relIndex J.val) +
          p ^ ((B.map S.rightHom).relIndex J.val).factorization p * w ((B.map S.rightHom).relIndex J.val))) ≤
      ∑ J : Subgroup (Multiplicative V × T),
        (w (p * Nat.card J) + p ^ (Nat.card J).factorization p * w (Nat.card J))) :
    let Δ := Multiplicative (ZMod p × V) × T
    ∃ _ : Fintype (Subgroup Δ), Nat.card Δ = B.index ∧
      (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
        ∑ K : Subgroup Δ, w (Nat.card K) := by
  classical
  let D := Multiplicative (ZMod p) × (Multiplicative V × T)
  let Δ := Multiplicative (ZMod p × V) × T
  let : Fintype (Subgroup D) := Fintype.ofFinite _
  let : Fintype (Subgroup Δ) := Fintype.ofFinite _
  let f : D ≃* Δ := MulEquiv.prodAssoc.symm
  have hupper := scalar_weighted_interval_le_prime_part S B hd w
  have hoff (J : Subgroup G) : ¬ ((∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
      (∃ j ∈ J, quotientConjAction S j ≠ 1)) := by
    rintro ⟨hb, j, _, hj⟩
    rcases hinactive with ht | ⟨b, hbH, hbne⟩
    · exact hj (by rw [ht]; rfl)
    · exact hbne (hb b hbH)
  have he := prime_cyclic_product_weighted_subgroup_sum (Q := Multiplicative V × T) (p := p) w
  have hex : (∑ K : Subgroup D, w (Nat.card K)) =
      ∑ J : Subgroup (Multiplicative V × T),
        (w (p * Nat.card J) + p ^ (Nat.card J).factorization p * w (Nat.card J)) := by
    rw [he]
    exact Finset.sum_congr rfl fun J _ => by rw [prime_character_card_of_elementary_sylow_factor hc J]
  have hsize : Nat.card D = B.index := by
    rw [extension_disjoint_bottom_index S B hd, Nat.card_prod, hq, mul_comm]
  refine ⟨inferInstance, (Nat.card_congr f.toEquiv).symm.trans hsize, ?_⟩
  refine ((hupper.trans_eq ?_).trans (weight_le.trans_eq hex.symm)).trans_eq
    (weighted_subgroup_sum_mulEquiv f w)
  exact Finset.sum_congr rfl fun J _ => by rw [if_neg (hoff J.val), one_mul]

/-- Adding a line with the same unit character enlarges the elementary module
in a matched scalar model. -/
def scalar_semidirect_add_line_equiv {T V : Type*} [Group T]
    [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (χ : T →* (ZMod p)ˣ) :
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let π : D →* T := SemidirectProduct.rightHom
    let σ := (scalarActionOfUnits (V := ZMod p) χ).comp π
    (Multiplicative (ZMod p) ⋊[linearActionMulAut σ] D) ≃*
      (Multiplicative (ZMod p × V) ⋊[linearActionMulAut (scalarActionOfUnits χ)] T) :=
  { toFun := fun x => ⟨Multiplicative.ofAdd
      (Multiplicative.toAdd x.left, Multiplicative.toAdd x.right.left), x.right.right⟩
    invFun := fun x => ⟨Multiplicative.ofAdd (Multiplicative.toAdd x.left).1,
      ⟨Multiplicative.ofAdd (Multiplicative.toAdd x.left).2, x.right⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }

open Classical in
/-- A matched scalar quotient model lifts through a repeated-prime layer
when its image order is divisible by the active image order of the layer. -/
theorem lift_repeated_prime_layer_matched_model {E G V T : Type*}
    [Group E] [Group G] [Finite E] [Finite G] [AddCommGroup V] [Finite V]
    [Group T] [Finite T] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (χ : T →* (ZMod p)ˣ) (hc : p.Coprime (Nat.card T))
    (hs : ∀ r : ℕ, r.Prime → r ∣ Nat.card χ.range → ¬ r ^ 2 ∣ Nat.card T)
    (himage : (if ∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1 then
      Nat.card (linearizeZModAction p (quotientConjAction S)).range else 1) ∣ Nat.card χ.range)
    (w : ℕ → ℕ) :
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let Δ := Multiplicative (ZMod p × V) ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    ∀ [Fintype (Subgroup D)], Nat.card D = (B.map S.rightHom).index →
      ((∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
          scalarPrimePartRankWeight p (Nat.card χ.range) w ((B.map S.rightHom).relIndex J.val)) ≤
        ∑ J : Subgroup D, scalarPrimePartRankWeight p (Nat.card χ.range) w (Nat.card J)) →
      ∃ _ : Fintype (Subgroup Δ), Nat.card Δ = B.index ∧
        (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
          ∑ K : Subgroup Δ, w (Nat.card K) := by
  classical
  let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
  let Δ := Multiplicative (ZMod p × V) ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
  let π : D →* T := SemidirectProduct.rightHom
  let σ := (scalarActionOfUnits (V := ZMod p) χ).comp π
  let P := Multiplicative (ZMod p) ⋊[linearActionMulAut σ] D
  dsimp only
  intro _ hq hweight
  let : Finite D := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite P := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype (Subgroup Δ) := Fintype.ofFinite _
  let : Fintype (Subgroup P) := Fintype.ofFinite _
  let f : P ≃* Δ := scalar_semidirect_add_line_equiv χ
  have hsize : Nat.card P = B.index := by
    rw [extension_disjoint_bottom_index S B hd, Nat.card_congr SemidirectProduct.equivProd,
      Nat.card_prod, hq, mul_comm]
  have hupper :
      (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
        ∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
          scalarPrimePartRankWeight p (Nat.card χ.range) w ((B.map S.rightHom).relIndex J.val) := by
    refine (scalar_weighted_interval_le_prime_part_rank_weight S B hd w).trans ?_
    exact Finset.sum_le_sum fun J _ =>
      scalarPrimePartRankWeight_mono_image Fact.out himage w _
  refine ⟨inferInstance, (Nat.card_congr f.toEquiv).symm.trans hsize, ?_⟩
  exact ((hupper.trans hweight).trans_eq (matched_scalar_model_rank_weight_sum χ hc hs w).symm).trans_eq
    (weighted_subgroup_sum_mulEquiv f w)

open Classical in
/-- A prime-index interval has exactly the ranks one and its index. -/
theorem prime_index_weighted_sum {G : Type*} [Group G] (H : Subgroup G)
    [Fintype {K : Subgroup G // H ≤ K}] (hp : H.index.Prime) (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) = w 1 + w H.index := by
  classical
  have hn : H ≠ ⊤ := fun he => hp.ne_one (Subgroup.index_eq_one.mpr he)
  have he (K : {K : Subgroup G // H ≤ K}) : K.val = H ∨ K.val = ⊤ := by
    rcases (Nat.dvd_prime hp).mp (Subgroup.index_dvd_of_le K.property) with hi | hi
    · exact Or.inr (Subgroup.index_eq_one.mp hi)
    · have h := Subgroup.relIndex_mul_index K.property
      rw [hi] at h
      have hrel : H.relIndex K.val = 1 := by
        apply Nat.eq_of_mul_eq_mul_right hp.pos
        simpa using h
      exact Or.inl (le_antisymm (Subgroup.relIndex_eq_one.mp hrel) K.property)
  let e : Bool ≃ {K : Subgroup G // H ≤ K} :=
    { toFun := fun b => if b then ⟨⊤, le_top⟩ else ⟨H, le_rfl⟩
      invFun := fun K => decide (K.val ≠ H)
      left_inv := fun b => by cases b <;> simp [hn.symm]
      right_inv := fun K => by
        apply Subtype.ext
        rcases he K with h | h <;> simp [h, hn.symm] }
  rw [← Equiv.sum_comp e]
  simp [e, add_comm, Subgroup.relIndex_top_right]

/-- Every group of prime order matches every rank weight of a prime-index interval. -/
theorem prime_index_weighted_comparison {G Q : Type*} [Group G] [Group Q] [Finite Q]
    (H : Subgroup G) [Fintype {K : Subgroup G // H ≤ K}] [Fintype (Subgroup Q)]
    (hp : H.index.Prime) (hq : Nat.card Q = H.index) (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) =
      ∑ J : Subgroup Q, w (Nat.card J) := by
  classical
  let : Fintype {J : Subgroup Q // (⊥ : Subgroup Q) ≤ J} := Fintype.ofFinite _
  let e : Subgroup Q ≃ {J : Subgroup Q // (⊥ : Subgroup Q) ≤ J} :=
    (Equiv.subtypeUnivEquiv fun _ => bot_le).symm
  have hpQ : (⊥ : Subgroup Q).index.Prime := by rwa [Subgroup.index_bot, hq]
  have h := prime_index_weighted_sum (⊥ : Subgroup Q) hpQ w
  rw [← Equiv.sum_comp e, Subgroup.index_bot, hq] at h
  have hv (J : Subgroup Q) : (e J).val = J := rfl
  rw [prime_index_weighted_sum H hp w]
  simpa only [Function.comp_apply, hv, Subgroup.relIndex_bot_left] using h.symm

/-- If the bottom has index `p ^ a * q`, a scalar action trivial on the
bottom has image order dividing the part `q` after cancelling `p ^ a`. -/
theorem prime_scalar_image_dvd_prime_complement {G : Type*} [Group G]
    {p a q : ℕ} [Fact p.Prime] (H : Subgroup G)
    (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hH : ∀ h ∈ H, ρ h = 1) (hi : H.index = p ^ a * q) :
    Nat.card ρ.range ∣ q := by
  have hk : H ≤ ρ.rangeRestrict.ker := by
    intro x hx
    apply Subtype.ext
    exact hH x hx
  have hd := Subgroup.index_dvd_of_le hk
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr ρ.rangeRestrict_surjective,
    Subgroup.card_top, hi] at hd
  have hp : p.Prime := Fact.out
  have hc : p.Coprime (p - 1) := (Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)
  exact ((hc.coprime_dvd_right (prime_scalar_image_dvd_units ρ)).symm.pow_right a).dvd_of_dvd_mul_left hd

/-- A cyclic complement of prime order admits the largest possible scalar
image over the prime field. -/
theorem exists_prime_complement_character {p q : ℕ} [Fact p.Prime] [Fact q.Prime] :
    ∃ χ : Multiplicative (ZMod q) →* (ZMod p)ˣ,
      Nat.card χ.range = if q ∣ p - 1 then q else 1 := by
  classical
  by_cases h : q ∣ p - 1
  · have hu : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q (hu.symm ▸ h)
    have hcard : Nat.card (Subgroup.zpowers x) = q := by rw [Nat.card_zpowers, hx]
    let e : Multiplicative (ZMod q) ≃* Subgroup.zpowers x :=
      (ZMod.ringEquivCongr hcard.symm).toAddEquiv.toMultiplicative.trans
        (zmodCyclicMulEquiv inferInstance)
    let χ := (Subgroup.zpowers x).subtype.comp e.toMonoidHom
    have hχ : χ.range = Subgroup.zpowers x := by
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        exact (e t).property
      · intro hy
        obtain ⟨t, ht⟩ := e.surjective ⟨y, hy⟩
        exact ⟨t, congrArg Subtype.val ht⟩
    exact ⟨χ, by rw [if_pos h, hχ, hcard]⟩
  · refine ⟨1, ?_⟩
    rw [if_neg h, MonoidHom.range_eq_bot_iff.mpr rfl, Subgroup.card_bot]

open Classical in
/-- A fixed maximal character of a prime complement supports the lift
through any avoided cyclic layer of the repeated prime. -/
theorem lift_repeated_prime_layer_prime_complement {E G V : Type*}
    [Group E] [Group G] [Finite E] [Finite G] [AddCommGroup V] [Finite V]
    {p a q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (hi : (B.map S.rightHom).index = p ^ a * q)
    (hpq : p ≠ q) (χ : Multiplicative (ZMod q) →* (ZMod p)ˣ)
    (hχ : Nat.card χ.range = if q ∣ p - 1 then q else 1)
    (w : ℕ → ℕ) :
    let T := Multiplicative (ZMod q)
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let Δ := Multiplicative (ZMod p × V) ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    ∀ [Fintype (Subgroup D)], Nat.card D = (B.map S.rightHom).index →
      ((∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
          scalarPrimePartRankWeight p (Nat.card χ.range) w ((B.map S.rightHom).relIndex J.val)) ≤
        ∑ J : Subgroup D, scalarPrimePartRankWeight p (Nat.card χ.range) w (Nat.card J)) →
      ∃ _ : Fintype (Subgroup Δ), Nat.card Δ = B.index ∧
        (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
          ∑ K : Subgroup Δ, w (Nat.card K) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hc : Nat.card (Multiplicative (ZMod q)) = q := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  dsimp only
  intro _ hsize hw
  refine lift_repeated_prime_layer_matched_model (V := V) S B hd χ ?_ ?_ ?_ w hsize hw
  · rw [hc]
    exact (Nat.coprime_primes hp hq).mpr hpq
  · intro r hr _
    rw [hc, pow_two]
    exact Nat.squarefree_iff_prime_squarefree.mp hq.squarefree r hr
  · split_ifs with hb
    · let ρ := linearizeZModAction p (quotientConjAction S)
      have hunit := prime_scalar_image_dvd_units ρ
      have hqdiv := prime_scalar_image_dvd_prime_complement (B.map S.rightHom) ρ
        (fun b hbmem => (linearized_quotientConjAction_eq_one S b).mpr (hb b hbmem)) hi
      rw [hχ]
      split_ifs with h
      · exact hqdiv
      · rcases (Nat.dvd_prime hq).mp hqdiv with he | he
        · exact he.dvd
        · exact (h (he ▸ hunit)).elim
    · exact one_dvd _

/-- A trivial elementary part provides the base of the scalar comparison at prime index. -/
theorem prime_index_scalar_model_base {G V : Type*} [Group G]
    [AddCommGroup V] [Unique V] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    [Module (ZMod p) V] (H : Subgroup G) [Fintype {K : Subgroup G // H ≤ K}]
    (hi : H.index = q) (χ : Multiplicative (ZMod q) →* (ZMod p)ˣ) :
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] Multiplicative (ZMod q)
    ∃ _ : Fintype (Subgroup D), Nat.card D = H.index ∧
      ∀ w : ℕ → ℕ, (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) =
        ∑ J : Subgroup D, w (Nat.card J) := by
  classical
  let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] Multiplicative (ZMod q)
  let : Finite D := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype (Subgroup D) := Fintype.ofFinite _
  have hcard : Nat.card D = H.index := by
    rw [hi, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
      Nat.card_congr (Multiplicative.toAdd (α := V)),
      Nat.card_congr (Multiplicative.toAdd (α := ZMod q)), Nat.card_unique, one_mul,
      Nat.card_eq_fintype_card, ZMod.card]
  exact ⟨inferInstance, hcard, fun w => prime_index_weighted_comparison H (by rw [hi]; exact Fact.out) hcard w⟩

/-- A quotient tower ending at index `q`. A kernel either lies in the
current bottom or has order `p`. -/
def HasRepeatedPrimeTower (p q : ℕ) {G : Type*} [Group G] :
    ℕ → Subgroup G → Prop
  | 0, H => H.index = q
  | n + 1, H => ∃ (N : Subgroup G) (_ : N.Normal),
      (N ≤ H ∨ Nat.card N = p) ∧
        HasRepeatedPrimeTower p q n (H.map (QuotientGroup.mk' N))

open Classical in
/-- The same maximal character yields one group comparison for all weights
along a tower whose avoided layers have order `p`. -/
theorem repeated_prime_tower_scalar_comparison {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (χ : Multiplicative (ZMod q) →* (ZMod p)ˣ)
    (hχ : Nat.card χ.range = if q ∣ p - 1 then q else 1)
    {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    [Fintype {K : Subgroup G // H ≤ K}] (n : ℕ) (ht : HasRepeatedPrimeTower p q n H) :
    (∃ a : ℕ, H.index = p ^ a * q) ∧
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Finite V) (_ : Module (ZMod p) V),
      let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] Multiplicative (ZMod q)
      ∃ _ : Fintype (Subgroup D), Nat.card D = H.index ∧
        ∀ w : ℕ → ℕ, (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
          ∑ J : Subgroup D, w (Nat.card J) := by
  classical
  induction n generalizing G with
  | zero =>
    have hq : H.index = q := ht
    obtain ⟨i, hsize, hall⟩ := prime_index_scalar_model_base (V := PUnit) H hq χ
    exact ⟨⟨0, by simpa using hq⟩, PUnit, inferInstance, inferInstance, inferInstance,
      i, hsize, fun w => (hall w).le⟩
  | succ n ih =>
    obtain ⟨N, hnormal, hN, ht'⟩ := ht
    let : N.Normal := hnormal
    let f := QuotientGroup.mk' N
    let B := H.map f
    let iB : Fintype {J : Subgroup (G ⧸ N) // B ≤ J} := Fintype.ofFinite _
    obtain ⟨⟨a, ha⟩, V, hV, hfin, hmod, i, hsize, hall⟩ := ih B ht'
    by_cases hNH : N ≤ H
    · have hker : f.ker ≤ H := (QuotientGroup.ker_mk' N).symm ▸ hNH
      have hi := H.index_map_eq (QuotientGroup.mk'_surjective N) hker
      exact ⟨⟨a, hi.symm.trans ha⟩, V, hV, hfin, hmod, i, hsize.trans hi,
        fun w => (weighted_relIndex_sum_map_of_ker_le H f (QuotientGroup.mk'_surjective N)
          hker w).trans_le (hall w)⟩
    · have hp : p.Prime := Fact.out
      have hcard := hN.resolve_left hNH
      let S := primeCyclicQuotientExtension N hp hcard
      let : Fintype {J : Subgroup (G ⧸ N) // H.map S.rightHom ≤ J} := iB
      have hd : Disjoint H S.rightHom.ker := (QuotientGroup.ker_mk' N).symm ▸
        disjoint_avoided_prime_kernel H N hp hcard hNH
      have hi := extension_disjoint_bottom_index S H hd
      change H.index = B.index * Nat.card (ZMod p) at hi
      rw [ha, Nat.card_eq_fintype_card, ZMod.card] at hi
      have hi' : H.index = p ^ (a + 1) * q := by
        simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hi
      let Δ := Multiplicative (ZMod p × V) ⋊[linearActionMulAut (scalarActionOfUnits χ)] Multiplicative (ZMod q)
      let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
      let iΔ : Fintype (Subgroup Δ) := Fintype.ofFinite _
      have hLift (w : ℕ → ℕ) := lift_repeated_prime_layer_prime_complement
        (V := V) S H hd ha hpq χ hχ w hsize
        (hall (scalarPrimePartRankWeight p (Nat.card χ.range) w))
      have hsizeΔ : Nat.card Δ = H.index := by
        obtain ⟨_, hsizeΔ, _⟩ := hLift (fun _ => 0)
        exact hsizeΔ
      refine ⟨⟨a + 1, hi'⟩, ZMod p × V, inferInstance, inferInstance, inferInstance, iΔ, hsizeΔ, ?_⟩
      intro w
      obtain ⟨j, _, hj⟩ := hLift w
      have hu : @Finset.univ (Subgroup Δ) j = @Finset.univ (Subgroup Δ) iΔ := by
        ext K
        simp
      rwa [hu] at hj

/-- For a repeated-prime tower, a single scalar semidirect product compares
the sizes of all relative ranks, as well as the entire interval. -/
theorem repeated_prime_tower_comparison {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (n : ℕ) (ht : HasRepeatedPrimeTower p q n H) :
    ∃ (Q : Type) (_ : Group Q), Nat.card Q = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Q) ∧
      ∀ m : ℕ, Nat.card (RelativeRank H m) ≤ Nat.card {J : Subgroup Q // Nat.card J = m} := by
  classical
  let : Fintype {K : Subgroup G // H ≤ K} := Fintype.ofFinite _
  obtain ⟨χ, hχ⟩ := exists_prime_complement_character (p := p) (q := q)
  obtain ⟨_, V, hV, hfin, hmod, i, hsize, hall⟩ :=
    repeated_prime_tower_scalar_comparison hpq χ hχ H n ht
  let Q := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] Multiplicative (ZMod q)
  refine ⟨Q, inferInstance, hsize, ?_, ?_⟩
  · simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Nat.card_eq_fintype_card,
      Nat.cast_id] using hall (fun _ => 1)
  · intro m
    let P (K : {K : Subgroup G // H ≤ K}) := H.relIndex K.val = m
    let R (J : Subgroup Q) := Nat.card J = m
    let : Fintype {K // P K} := Fintype.ofFinite _
    let : Fintype {J : Subgroup Q // R J} := Fintype.ofFinite _
    let e : RelativeRank H m ≃ {K // P K} :=
      { toFun := fun K => ⟨⟨K.val, K.property.1⟩, K.property.2⟩
        invFun := fun K => ⟨K.val.val, K.val.property, K.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := hall (fun r => if r = m then 1 else 0)
    change (∑ K, if P K then 1 else 0) ≤ ∑ J, if R J then 1 else 0 at h
    rw [Finset.sum_boole, Finset.sum_boole, ← Fintype.card_subtype P, ← Fintype.card_subtype R,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
    exact (Nat.card_congr e).le.trans h

/-- A direct factor of order `p` can be included as an extra coordinate of
the elementary acting group while leaving its action on the kernel trivial. -/
def coprime_by_elementary_add_line_equiv {N V : Type*} [Group N] [AddCommGroup V]
    {p : ℕ} (ψ : Multiplicative V →* MulAut N) :
    let ψ' : Multiplicative (ZMod p × V) →* _ :=
      ψ.comp (MonoidHom.snd (Multiplicative (ZMod p)) (Multiplicative V))
    (Multiplicative (ZMod p) × (N ⋊[ψ] Multiplicative V)) ≃*
      (N ⋊[ψ'] Multiplicative (ZMod p × V)) :=
  { toFun := fun x => ⟨x.2.left, (x.1, x.2.right)⟩
    invFun := fun x => (x.right.1, ⟨x.left, x.right.2⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }

open Classical in
/-- If `q` cannot act by prime-field scalars on a line of order `p`, an
avoided `p`-layer lifts the coprime-by-elementary model by a central line. -/
theorem lift_repeated_prime_over_coprime_by_elementary {E G V : Type*}
    [Group E] [Group G] [Finite E] [Finite G] [AddCommGroup V] [Finite V]
    {p a q : ℕ} [Fact p.Prime] [Fact q.Prime] [Module (ZMod p) V]
    (hpq : p ≠ q) (hq : ¬ q ∣ p - 1)
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (hi : (B.map S.rightHom).index = p ^ a * q)
    (ψ : Multiplicative V →* MulAut (Multiplicative (ZMod q))) :
    let D := Multiplicative (ZMod q) ⋊[ψ] Multiplicative V
    let ψ' : Multiplicative (ZMod p × V) →* _ :=
      ψ.comp (MonoidHom.snd (Multiplicative (ZMod p)) (Multiplicative V))
    let Δ := Multiplicative (ZMod q) ⋊[ψ'] Multiplicative (ZMod p × V)
    ∀ [Fintype (Subgroup D)], Nat.card D = (B.map S.rightHom).index →
      (∀ w : ℕ → ℕ, (∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
          w ((B.map S.rightHom).relIndex J.val)) ≤ ∑ J : Subgroup D, w (Nat.card J)) →
      ∃ _ : Fintype (Subgroup Δ), Nat.card Δ = B.index ∧
        ∀ w : ℕ → ℕ, (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
          ∑ K : Subgroup Δ, w (Nat.card K) := by
  classical
  let H := B.map S.rightHom
  let D := Multiplicative (ZMod q) ⋊[ψ] Multiplicative V
  let ψ' : Multiplicative (ZMod p × V) →* _ :=
      ψ.comp (MonoidHom.snd (Multiplicative (ZMod p)) (Multiplicative V))
  let Δ := Multiplicative (ZMod q) ⋊[ψ'] Multiplicative (ZMod p × V)
  let P := Multiplicative (ZMod p) × D
  dsimp only
  intro _ hsize hall
  let : Finite D := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype (Subgroup P) := Fintype.ofFinite _
  let : Fintype (Subgroup Δ) := Fintype.ofFinite _
  let e : P ≃* Δ := coprime_by_elementary_add_line_equiv ψ
  have hc : p.Coprime (Nat.card (Multiplicative (ZMod q))) := by
    change p.Coprime (Nat.card (ZMod q))
    rw [Nat.card_eq_fintype_card, ZMod.card]
    exact (Nat.coprime_primes Fact.out Fact.out).mpr hpq
  have hsizeP : Nat.card P = B.index := by
    rw [extension_disjoint_bottom_index S B hd, Nat.card_prod, hsize, mul_comm]
  have hoff (J : Subgroup G) : ¬ ((∀ b ∈ H, quotientConjAction S b = 1) ∧
      (∃ j ∈ J, quotientConjAction S j ≠ 1)) := by
    rintro ⟨hb, j, _, hj⟩
    let ρ := linearizeZModAction p (quotientConjAction S)
    have hunit := prime_scalar_image_dvd_units ρ
    have hdiv := prime_scalar_image_dvd_prime_complement H ρ
      (fun b hbmem => (linearized_quotientConjAction_eq_one S b).mpr (hb b hbmem)) hi
    have hcard : Nat.card ρ.range = 1 := by
      rcases (Nat.dvd_prime (Fact.out : q.Prime)).mp hdiv with h | h
      · exact h
      · exact (hq (h ▸ hunit)).elim
    have hk : ρ.range = ⊥ := Subgroup.card_eq_one.mp hcard
    have hjmem : ρ j ∈ ρ.range := ⟨j, rfl⟩
    have hρ : ρ j = 1 := Subgroup.mem_bot.mp (hk ▸ hjmem)
    exact hj ((linearized_quotientConjAction_eq_one S j).mp hρ)
  refine ⟨inferInstance, (Nat.card_congr e.toEquiv).symm.trans hsizeP, ?_⟩
  intro w
  let w' (r : ℕ) := w (p * r) + p ^ r.factorization p * w r
  have hupper := scalar_weighted_interval_le_prime_part S B hd w
  have hsource : (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
      ∑ J : {J : Subgroup G // H ≤ J}, w' (H.relIndex J.val) := by
    refine hupper.trans_eq (Finset.sum_congr rfl ?_)
    intro J _
    rw [if_neg (hoff J.val), one_mul]
  have htarget : (∑ K : Subgroup P, w (Nat.card K)) = ∑ J : Subgroup D, w' (Nat.card J) := by
    rw [prime_cyclic_product_weighted_subgroup_sum]
    exact Finset.sum_congr rfl fun J _ => by
      rw [prime_character_card_of_coprime_by_elementary hc ψ J]
  exact ((hsource.trans (hall w')).trans_eq htarget.symm).trans_eq
    (weighted_subgroup_sum_mulEquiv e w)

open Classical in
/-- Each subgroup of a coprime direct product has a subgroup of the same
order in the corresponding scalar semidirect product. -/
theorem scalar_semidirect_subgroup_rank_embedding {V T : Type*}
    [AddCommGroup V] [Finite V] [Group T] [Finite T]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] (χ : T →* (ZMod p)ˣ)
    (hc : p.Coprime (Nat.card T)) :
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    ∃ e : Subgroup (Multiplicative V × T) ↪ Subgroup D,
      ∀ J, Nat.card (e J) = Nat.card J := by
  classical
  let ψ := linearActionMulAut (scalarActionOfUnits (V := V) χ)
  let D := Multiplicative V ⋊[ψ] T
  have hcardV : Nat.card (Multiplicative V) = p ^ Module.finrank (ZMod p) V := by
    let : Fintype V := Fintype.ofFinite _
    change Nat.card V = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hcop : (⊥ : Subgroup (Multiplicative V)).index.Coprime (⊥ : Subgroup T).index := by
    rw [Subgroup.index_bot, Subgroup.index_bot, hcardV]
    exact hc.pow_left _
  have hs (J : Subgroup (Multiplicative V × T)) :
      ∃ U : Subgroup (Multiplicative V), ∃ W : Subgroup T, J = U.prod W := by
    have hb : (⊥ : Subgroup (Multiplicative V)).prod (⊥ : Subgroup T) ≤ J := by
      intro x hx
      have he : x = (1 : Multiplicative V × T) :=
        Prod.ext (Subgroup.mem_bot.mp hx.1) (Subgroup.mem_bot.mp hx.2)
      exact he.symm ▸ J.one_mem
    obtain ⟨U, W, _, _, h⟩ := coprime_product_overgroup _ _ hcop hb
    exact ⟨U, W, h⟩
  choose U W hUW using hs
  have hinv (J : Subgroup (Multiplicative V × T)) (t : T)
      (x : Multiplicative V) (hx : x ∈ U J) : ψ t x ∈ U J := by
    let L : AddSubgroup V := (U J).toAddSubgroup
    let X := AddSubgroup.toZModSubmodule p L
    change (↑(χ t) : ZMod p) • Multiplicative.toAdd x ∈ X
    exact X.smul_mem _ hx
  let e (J : Subgroup (Multiplicative V × T)) : Subgroup D :=
    { carrier := {x | x.left ∈ U J ∧ x.right ∈ W J}
      one_mem' := ⟨(U J).one_mem, (W J).one_mem⟩
      mul_mem' := fun hx hy => ⟨(U J).mul_mem hx.1 (hinv J _ _ hy.1), (W J).mul_mem hx.2 hy.2⟩
      inv_mem' := fun hx => ⟨hinv J _ _ ((U J).inv_mem hx.1), (W J).inv_mem hx.2⟩ }
  let toOrdinary (x : D) : Multiplicative V × T := (x.left, x.right)
  have he (J : Subgroup (Multiplicative V × T)) (x : D) : x ∈ e J ↔ toOrdinary x ∈ J := by
    conv_rhs => rw [hUW J]
    rfl
  have hi : Function.Injective e := by
    intro J K h
    ext x
    let y : D := ⟨x.1, x.2⟩
    change toOrdinary y ∈ J ↔ toOrdinary y ∈ K
    rw [← he J, ← he K, h]
  refine ⟨⟨e, hi⟩, ?_⟩
  intro J
  exact Nat.card_congr
    { toFun := fun x => ⟨toOrdinary x.val, (he J x.val).mp x.property⟩
      invFun := fun x => ⟨⟨x.val.1, x.val.2⟩, (he J _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end LeftToSolve.MO242299
