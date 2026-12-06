import Mathlib

namespace LeftToSolve.MO242299

open scoped Pointwise

/-- A normal bottom gives the comparison group of the required order. -/
theorem normal_bottom {G : Type} [Group G] (H : Subgroup G) [H.Normal] :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  refine ⟨G ⧸ H, inferInstance, rfl, ?_⟩
  exact le_of_eq (Nat.card_congr (QuotientGroup.comapMk'OrderIso H).symm.toEquiv)

/-- Intersecting with a transitive subgroup injects the interval into its own interval. -/
theorem restrict_injective {G : Type*} [Group G] (H P : Subgroup G)
    (hPH : ∀ g : G, ∃ p ∈ P, ∃ h ∈ H, p * h = g) :
    Function.Injective
      (fun K : {K : Subgroup G // H ≤ K} =>
        (⟨K.val.subgroupOf P, Subgroup.subgroupOf_mono P K.property⟩ :
          {J : Subgroup P // H.subgroupOf P ≤ J})) := by
  intro K L heq
  have heq' : K.val.subgroupOf P = L.val.subgroupOf P := congrArg Subtype.val heq
  apply Subtype.ext
  apply le_antisymm
  · intro g hg
    obtain ⟨p, hp, h, hh, rfl⟩ := hPH g
    have hpk : (⟨p, hp⟩ : P) ∈ K.val.subgroupOf P := by
      change p ∈ K.val
      simpa using K.val.mul_mem hg (K.val.inv_mem (K.property hh))
    rw [heq'] at hpk
    exact L.val.mul_mem hpk (L.property hh)
  · intro g hg
    obtain ⟨p, hp, h, hh, rfl⟩ := hPH g
    have hpl : (⟨p, hp⟩ : P) ∈ L.val.subgroupOf P := by
      change p ∈ L.val
      simpa using L.val.mul_mem hg (L.val.inv_mem (L.property hh))
    rw [← heq'] at hpl
    exact K.val.mul_mem hpl (K.property hh)

/-- The transitive subgroup has the same coset index as the original interval. -/
theorem restrict_index {G : Type*} [Group G] (H P : Subgroup G)
    (hPH : ∀ g : G, ∃ p ∈ P, ∃ h ∈ H, p * h = g) :
    (H.subgroupOf P).index = H.index := by
  have rel (p q : P) :
      QuotientGroup.leftRel (H.subgroupOf P) p q ↔
        QuotientGroup.leftRel H (p : G) (q : G) := by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    rfl
  let f : P ⧸ H.subgroupOf P → G ⧸ H :=
    Quotient.map' (fun p : P => (p : G)) (fun p q hp => (rel p q).mp hp)
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro p q hpq
      exact Quotient.sound ((rel p q).mpr (Quotient.exact hpq))
    · intro a
      refine Quotient.inductionOn a ?_
      intro g
      obtain ⟨p, hp, h, hh, rfl⟩ := hPH g
      refine ⟨QuotientGroup.mk (⟨p, hp⟩ : P), Quotient.sound ?_⟩
      have hx : QuotientGroup.leftRel H p (p * h) := by
        simpa [QuotientGroup.leftRel_apply] using hh
      exact hx
  exact Nat.card_congr (Equiv.ofBijective f hf)

/-- Restriction to a transitive subgroup preserves each overgroup's relative index. -/
theorem restrict_relIndex {G : Type*} [Group G] {H P K : Subgroup G} (hHK : H ≤ K)
    (hPH : ∀ g : G, ∃ p ∈ P, ∃ h ∈ H, p * h = g) :
    (H.subgroupOf P).relIndex (K.subgroupOf P) = H.relIndex K := by
  change (H.comap P.subtype).relIndex (K.subgroupOf P) = H.relIndex K
  rw [Subgroup.relIndex_comap]
  have hmap : (K.subgroupOf P).map P.subtype = P ⊓ K := by
    ext x
    constructor
    · rintro ⟨p, hpk, rfl⟩
      exact ⟨p.property, hpk⟩
    · rintro ⟨hxp, hxk⟩
      exact ⟨⟨x, hxp⟩, hxk, rfl⟩
  rw [hmap, ← Subgroup.relIndex_subgroupOf (H := H) (show P ⊓ K ≤ K from inf_le_right),
    Subgroup.inf_subgroupOf_right]
  exact restrict_index (H.subgroupOf K) (P.subgroupOf K) (by
    intro g
    obtain ⟨p, hp, h, hh, he⟩ := hPH (g : G)
    have hpk : p ∈ K := by
      have hm := K.mul_mem g.property (K.inv_mem (hHK hh))
      simpa [← he] using hm
    exact ⟨⟨p, hpk⟩, hp, ⟨h, hHK hh⟩, hh, Subtype.ext he⟩)

/-- Subgroups of coprime indices give a factorization of the ambient group. -/
theorem factor_of_coprime_index {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    (coprime : Nat.Coprime H.index K.index) :
    ∀ g : G, ∃ x ∈ K, ∃ h ∈ H, x * h = g := by
  classical
  have hdvd : H.index ∣ H.relIndex K * K.index := by
    rw [← Subgroup.inf_relIndex_right, Subgroup.relIndex_mul_index inf_le_right,
      ← Subgroup.relIndex_mul_index (show H ⊓ K ≤ H from inf_le_left)]
    exact dvd_mul_left _ _
  have hdiv : H.index ∣ H.relIndex K := coprime.dvd_of_dvd_mul_right hdvd
  let f : K ⧸ H.subgroupOf K → G ⧸ H :=
    Quotient.map' (fun k : K => (k : G)) (by
      intro x y h
      rw [QuotientGroup.leftRel_apply] at h ⊢
      exact h)
  have hinj : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v huv
    have hr : QuotientGroup.leftRel H (u : G) (v : G) := Quotient.exact huv
    apply Quotient.sound
    change QuotientGroup.leftRel (H.subgroupOf K) u v
    rw [QuotientGroup.leftRel_apply] at hr ⊢
    exact hr
  have hle : H.relIndex K ≤ H.index := Nat.card_le_card_of_injective f hinj
  have hpos : 0 < H.relIndex K := Nat.card_pos
  have heq : H.relIndex K = H.index := le_antisymm hle (Nat.le_of_dvd hpos hdiv)
  let : Fintype (K ⧸ H.subgroupOf K) := Fintype.ofFinite _
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hcard : Fintype.card (K ⧸ H.subgroupOf K) = Fintype.card (G ⧸ H) := by
    change Nat.card (K ⧸ H.subgroupOf K) = Nat.card (G ⧸ H) at heq
    simpa only [Nat.card_eq_fintype_card] using heq
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).surjective
  intro g
  obtain ⟨q, hq⟩ := hsurj (QuotientGroup.mk g)
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
  have hk : QuotientGroup.leftRel H (k : G) g := Quotient.exact hq
  rw [QuotientGroup.leftRel_apply] at hk
  exact ⟨k, k.property, (k : G)⁻¹ * g, hk, by simp⟩

/-- At prime-power index, any Sylow subgroup for the corresponding prime is transitive. -/
theorem sylow_transitive {G : Type*} [Group G] [Finite G] {p a : ℕ} [Fact p.Prime]
    (H : Subgroup G) (hindex : H.index = p ^ a) (P : Sylow p G) :
    ∀ g : G, ∃ x ∈ (P : Subgroup G), ∃ h ∈ H, x * h = g := by
  apply factor_of_coprime_index
  rw [hindex]
  exact ((Fact.out : p.Prime).coprime_pow_of_not_dvd P.not_dvd_index).symm

/-- A comparison for a transitive subgroup is a comparison for the original group. -/
theorem lift_comparison {G : Type} [Group G] [Finite G] (H P : Subgroup G)
    (hPH : ∀ g : G, ∃ p ∈ P, ∃ h ∈ H, p * h = g)
    (comparison : ∃ (Γ : Type) (_ : Group Γ),
      Nat.card Γ = (H.subgroupOf P).index ∧
        Nat.card {J : Subgroup P // H.subgroupOf P ≤ J} ≤ Nat.card (Subgroup Γ)) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  obtain ⟨Γ, hΓ, hcard, hsub⟩ := comparison
  exact ⟨Γ, hΓ, hcard.trans (restrict_index H P hPH),
    (Nat.card_le_card_of_injective _ (restrict_injective H P hPH)).trans hsub⟩

/-- The upstream comparison at a prime index, without assuming the bottom is normal. -/
theorem prime_index {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (hp : H.index.Prime) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  classical
  let : Fact H.index.Prime := ⟨hp⟩
  let Γ := Multiplicative (ZMod H.index)
  have ends (K : {K : Subgroup G // H ≤ K}) : K.val = H ∨ K.val = ⊤ := by
    obtain h | h := (Nat.dvd_prime hp).mp (Subgroup.index_dvd_of_le K.property)
    · exact Or.inr (Subgroup.index_eq_one.mp h)
    · have hmul := Subgroup.relIndex_mul_index K.property
      rw [h] at hmul
      have hrel : H.relIndex K.val = 1 := by
        apply Nat.eq_of_mul_eq_mul_right hp.pos
        simpa using hmul
      exact Or.inl (le_antisymm (Subgroup.relIndex_eq_one.mp hrel) K.property)
  let f (K : {K : Subgroup G // H ≤ K}) : Subgroup Γ :=
    if K.val = H then ⊥ else ⊤
  have hf : Function.Injective f := by
    intro K L h
    apply Subtype.ext
    by_cases hK : K.val = H <;> by_cases hL : L.val = H
    · exact hK.trans hL.symm
    · simp [f, hK, hL] at h
    · simp [f, hK, hL] at h
    · exact ((ends K).resolve_left hK).trans ((ends L).resolve_left hL).symm
  refine ⟨Γ, inferInstance, ?_, Nat.card_le_card_of_injective f hf⟩
  change Nat.card (ZMod H.index) = H.index
  rw [Nat.card_eq_fintype_card, ZMod.card]

end LeftToSolve.MO242299
