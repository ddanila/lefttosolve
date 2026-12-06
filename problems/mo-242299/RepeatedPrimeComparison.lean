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
/-- A marked comparison with a matched scalar quotient model lifts through
an active repeated-prime layer, increasing its elementary abelian dimension. -/
theorem lift_active_repeated_prime_layer {E G V T : Type*}
    [Group E] [Group G] [Finite E] [Finite G] [AddCommGroup V] [Finite V]
    [Group T] [Finite T] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker) (hb : ∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1)
    (χ : T →* (ZMod p)ˣ) (hc : p.Coprime (Nat.card T))
    (hs : ∀ r : ℕ, r.Prime → r ∣ Nat.card χ.range → ¬ r ^ 2 ∣ Nat.card T)
    (horder : Nat.card (linearizeZModAction p (quotientConjAction S)).range = Nat.card χ.range)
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
    simpa only [if_pos hb, horder] using scalar_weighted_interval_le_prime_part_rank_weight S B hd w
  refine ⟨inferInstance, (Nat.card_congr f.toEquiv).symm.trans hsize, ?_⟩
  exact ((hupper.trans hweight).trans_eq (matched_scalar_model_rank_weight_sum χ hc hs w).symm).trans_eq
    (weighted_subgroup_sum_mulEquiv f w)

end LeftToSolve.MO242299
