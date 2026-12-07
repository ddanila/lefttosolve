import RelativeCocycles
import SharedScalarLayerComparison

namespace LeftToSolve.MO242299

/-- The cocycles count the avoiding part of a prime-layer fiber that
has a reference complement. -/
theorem prime_avoiding_fiber_card_eq_scalar_cocycles
    {G : Type*} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.card N = p)
    (J : Subgroup (G ⧸ N)) (hJ : H.map (QuotientGroup.mk' N) ≤ J)
    (hcompl : Nonempty {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ ¬ N ≤ K}) :
    let S := primeCyclicQuotientExtension N (Fact.out : p.Prime) hN
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ ¬ N ≤ K} =
      Nat.card (RelativeCocycles ((H.map (QuotientGroup.mk' N)).subgroupOf J)
        ((linearizeZModAction p (quotientConjAction S)).comp J.subtype)) := by
  let S := primeCyclicQuotientExtension N (Fact.out : p.Prime) hN
  obtain ⟨K⟩ := hcompl
  have hdis : Disjoint K.val S.rightHom.ker := by
    change Disjoint K.val (QuotientGroup.mk' N).ker
    rw [QuotientGroup.ker_mk']
    exact disjoint_avoided_prime_kernel K.val N Fact.out hN K.property.2.2
  have hh := scalar_fiber_card_eq_relative_cocycles_of_complement S H J
    ⟨K.val, K.property.1, K.property.2.1⟩ hdis
  change Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J} = _ at hh
  rw [prime_quotient_fiber_card_eq_avoiding_add_one H N J hJ] at hh
  exact Nat.add_right_cancel hh

/-- The canonical scalar cocycles bound the avoiding fiber even when
the source extension has no avoiding lift over that projection. -/
theorem prime_avoiding_fiber_card_le_scalar_cocycles
    {G : Type*} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.card N = p)
    (J : Subgroup (G ⧸ N)) (hJ : H.map (QuotientGroup.mk' N) ≤ J) :
    let S := primeCyclicQuotientExtension N (Fact.out : p.Prime) hN
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ ¬ N ≤ K} ≤
      Nat.card (RelativeCocycles ((H.map (QuotientGroup.mk' N)).subgroupOf J)
        ((linearizeZModAction p (quotientConjAction S)).comp J.subtype)) := by
  classical
  by_cases h : Nonempty {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ ¬ N ≤ K}
  · exact (prime_avoiding_fiber_card_eq_scalar_cocycles H N hN J hJ h).le
  · rw [Finite.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)]
    exact Nat.zero_le _

/-- A section gives an avoiding lift over each model subgroup. -/
theorem prime_fiber_has_avoiding_lift_of_section {D : Type*} [Group D] [Finite D]
    (M : Subgroup D) [M.Normal] {p : ℕ} (hp : p.Prime) (hM : Nat.card M = p)
    (s : D ⧸ M →* D) (hs : ∀ x, QuotientGroup.mk' M (s x) = x)
    (J : Subgroup (D ⧸ M)) :
    Nonempty {L : Subgroup D // L.map (QuotientGroup.mk' M) = J ∧ ¬ M ≤ L} := by
  let r := QuotientGroup.mk' M
  let f := s.comp J.subtype
  have hm : f.range.map r = J := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      change r (s y.val) ∈ J
      rw [show r (s y.val) = y.val from hs y.val]
      exact y.property
    · intro hx
      exact ⟨s x, ⟨⟨x, hx⟩, rfl⟩, hs x⟩
  refine ⟨⟨f.range, hm, ?_⟩⟩
  intro h
  have hbot : M = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨y, hy⟩ := h hx
    have hy' : y = 1 := Subtype.ext ((hs y.val).symm.trans
      ((congrArg (fun z : D => r z) hy).trans ((QuotientGroup.eq_one_iff x).mpr hx)))
    exact Subgroup.mem_bot.mpr (hy.symm.trans (hy' ▸ map_one f))
  exact hp.ne_one (hM.symm.trans (by rw [hbot, Subgroup.card_bot]))

/-- A split scalar model can lift an exact relative homomorphism
comparison when it covers the relative cocycles and preserves centrality.
Only projections admitting an avoiding lift need a cocycle comparison. -/
theorem exact_relative_hom_model_of_split_scalar_cocycle_comparison
    {G D : Type} [Group G] [Finite G] [Group D] [Finite D]
    (H N : Subgroup G) [N.Normal] (M : Subgroup D) [M.Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.card N = p) (hM : Nat.card M = p)
    (havoid : ¬ N ≤ H) (hi : Nat.card (D ⧸ M) = (H.map (QuotientGroup.mk' N)).index)
    (e : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ↪ Subgroup (D ⧸ M))
    (he : ∀ J, Nat.card (e J) = (H.map (QuotientGroup.mk' N)).relIndex J.val)
    (hhom : ∀ (A : Type) [CommGroup A] [Finite A],
      ∀ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
        Nat.card {g : J.val →* A // ∀ x ∈ (H.map (QuotientGroup.mk' N)).subgroupOf J.val, g x = 1} ≤
          Nat.card (e J →* A))
    (hcocycles : ∀ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
      Nonempty {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val ∧ ¬ N ≤ K} →
      let S := primeCyclicQuotientExtension N (Fact.out : p.Prime) hN
      let R := primeCyclicQuotientExtension M (Fact.out : p.Prime) hM
      Nat.card (RelativeCocycles ((H.map (QuotientGroup.mk' N)).subgroupOf J.val)
        ((linearizeZModAction p (quotientConjAction S)).comp J.val.subtype)) ≤
        Nat.card (RelativeCocycles (⊥ : Subgroup (e J))
          ((linearizeZModAction p (quotientConjAction R)).comp (e J).subtype)))
    (s : D ⧸ M →* D) (hs : ∀ x, QuotientGroup.mk' M (s x) = x)
    (hcentral : ∀ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
      let K := J.val.comap (QuotientGroup.mk' N)
      let L := (e J).comap (QuotientGroup.mk' M)
      N.subgroupOf K ≤ Subgroup.center K → M.subgroupOf L ≤ Subgroup.center L) :
    HasExactRelativeHomModel H := by
  classical
  apply exact_relative_hom_model_of_split_prime_fiber_comparison H N M Fact.out hN hM havoid hi e he hhom _ s hs hcentral
  intro J
  by_cases h : Nonempty {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val ∧ ¬ N ≤ K}
  swap
  · rw [Finite.card_eq_zero_iff.mpr (not_nonempty_iff.mp h)]
    exact Nat.zero_le _
  obtain ⟨L⟩ := prime_fiber_has_avoiding_lift_of_section M Fact.out hM s hs (e J)
  have hc := prime_avoiding_fiber_card_eq_scalar_cocycles (⊥ : Subgroup D) M hM (e J)
    (by rw [Subgroup.map_bot]; exact bot_le) ⟨⟨L.val, bot_le, L.property⟩⟩
  have hcard : Nat.card {L : Subgroup D // L.map (QuotientGroup.mk' M) = e J ∧ ¬ M ≤ L} =
      Nat.card {L : Subgroup D // (⊥ : Subgroup D) ≤ L ∧ L.map (QuotientGroup.mk' M) = e J ∧ ¬ M ≤ L} := by
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => ⟨fun h => ⟨bot_le, h⟩, And.right⟩))
  rw [hcard, hc]
  rw [prime_avoiding_fiber_card_eq_scalar_cocycles H N hN J.val J.property h]
  rw [Subgroup.map_bot, Subgroup.bot_subgroupOf]
  exact hcocycles J h

end LeftToSolve.MO242299
