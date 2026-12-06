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

end LeftToSolve.MO242299
