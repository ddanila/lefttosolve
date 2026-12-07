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

private theorem prime_not_le_of_disjoint
    {G : Type*} [Group G] [Finite G] {K N : Subgroup G} {p : ℕ}
    (hp : p.Prime) (hN : Nat.card N = p) (hdisj : Disjoint K N) : ¬ N ≤ K := by
  intro h
  have hbot : N ≤ ⊥ := (le_inf h le_rfl).trans (disjoint_iff_inf_le.mp hdisj)
  exact hp.ne_one (hN.symm.trans (Subgroup.card_eq_one.mpr (bot_unique hbot)))

private theorem prime_disjoint_fiber_card_le_avoiding
    {G : Type*} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p) (J : Subgroup (G ⧸ N)) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N} ≤
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ ¬ N ≤ K} := by
  let A := {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ ¬ N ≤ K}
  let D := {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N}
  let f (K : D) : A :=
    ⟨K.val, K.property.1, K.property.2.1, prime_not_le_of_disjoint hp hN K.property.2.2⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun z : A => z.val) h))

/-- If every avoiding fiber has at most one element, a central direct
factor suffices and retains the quotient model's relative homomorphism bounds. -/
theorem exact_relative_hom_model_of_unit_avoiding_fibers
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.card N = p) (havoid : ¬ N ≤ H)
    (hmodel : HasExactRelativeHomModel (H.map (QuotientGroup.mk' N)))
    (hfib : ∀ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val ∧ ¬ N ≤ K} ≤ 1) :
    HasExactRelativeHomModel H := by
  obtain ⟨T, _, _, hT, e, he, hh⟩ := hmodel
  let hp : p.Prime := Fact.out
  refine exact_relative_hom_model_lift_avoided_prime_of_fiber_homs H N
    (disjoint_avoided_prime_kernel H N hp hN havoid) hp hN hT e he hh ?_
  intro J
  let : Finite (e J →* N) := Finite.of_injective (fun φ : e J →* N => (φ : e J → N)) DFunLike.coe_injective
  exact ((prime_disjoint_fiber_card_le_avoiding H N hp hN J.val).trans (hfib J)).trans
    (Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Finite.card_pos_iff.mpr ⟨1⟩)))

/-- An active projected bottom removes the extra scalar factor from the
prime-part bound for every avoiding fiber. -/
theorem prime_avoiding_fiber_card_le_prime_part_of_active
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.card N = p)
    (J : Subgroup (G ⧸ N)) (hJ : H.map (QuotientGroup.mk' N) ≤ J)
    (hactive :
      let S := primeCyclicQuotientExtension N (Fact.out : p.Prime) hN
      ∃ b ∈ H.map (QuotientGroup.mk' N), linearizeZModAction p (quotientConjAction S) b ≠ 1) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ ¬ N ≤ K} ≤
      p ^ ((H.map (QuotientGroup.mk' N)).relIndex J).factorization p := by
  classical
  refine (prime_avoiding_fiber_card_le_scalar_cocycles H N hN J hJ).trans ?_
  let ρ := linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))
  let C := (H.map (QuotientGroup.mk' N)).subgroupOf J
  obtain ⟨x, hx, hρ⟩ := hactive
  have he : ¬ ((∀ h ∈ C, (ρ.comp J.subtype) h = 1) ∧ (∃ g : J, (ρ.comp J.subtype) g ≠ 1)) :=
    fun h => hρ (h.1 ⟨x, hJ hx⟩ hx)
  change Nat.card (RelativeCocycles C (ρ.comp J.subtype)) ≤ p ^ C.index.factorization p
  simpa only [if_neg he, one_mul] using scalar_relative_cocycles_card_le_prime_part C (ρ.comp J.subtype)

/-- A relative scalar cocycle vanishes at any element conjugating a
nontrivially acting member of the bottom back into the bottom. -/
theorem scalar_relative_cocycle_zero_of_active_conjugate
    {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (c : RelativeCocycles H ρ) (g x : G) (hx : x ∈ H) (hy : g⁻¹ * x * g ∈ H)
    (hρ : ρ x ≠ 1) : c.val g = 0 := by
  let y := g⁻¹ * x * g
  have heq : x * g = g * y := by dsimp [y]; group
  have hfix := (c.property.1 x g).symm.trans ((congrArg c.val heq).trans (c.property.1 g y))
  rw [c.property.2 x hx, c.property.2 y hy, zero_add, map_zero, add_zero] at hfix
  by_contra hn
  have hd : ρ x = 1 := by
    apply LinearEquiv.ext
    intro v
    have hv : v = (v / c.val g) • c.val g := by
      change v = v / c.val g * c.val g
      rw [div_mul_cancel₀ _ hn]
    conv_lhs => rw [hv, map_smul, hfix]
    exact hv.symm
  exact hρ hd

/-- It suffices that elements with an active overlap of the two bottoms
generate the ambient group. -/
theorem scalar_relative_cocycles_card_le_one_of_active_overlap
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hgen : Subgroup.closure {g : G | ∃ x ∈ H, g⁻¹ * x * g ∈ H ∧ ρ x ≠ 1} = ⊤) :
    Nat.card (RelativeCocycles H ρ) ≤ 1 := by
  have hzero (c : RelativeCocycles H ρ) (g : G) : c.val g = 0 := by
    let Z : Subgroup G :=
      { carrier := {g | c.val g = 0}
        one_mem' := c.property.2 1 H.one_mem
        mul_mem' := fun {x y} hx hy => by
          change c.val (x * y) = 0
          rw [c.property.1, show c.val x = 0 from hx, show c.val y = 0 from hy, map_zero, zero_add]
        inv_mem' := fun {x} hx => by
          change c.val x⁻¹ = 0
          have h := c.property.1 x x⁻¹
          rw [mul_inv_cancel, c.property.2 1 H.one_mem, show c.val x = 0 from hx, zero_add] at h
          exact (ρ x).injective (h.symm.trans (map_zero _).symm) }
    have hZ : Subgroup.closure {g : G | ∃ x ∈ H, g⁻¹ * x * g ∈ H ∧ ρ x ≠ 1} ≤ Z := by
      rw [Subgroup.closure_le]
      rintro x ⟨y, hy, hx, hρ⟩
      exact scalar_relative_cocycle_zero_of_active_conjugate H ρ c x y hy hx hρ
    exact hZ (hgen.symm ▸ Subgroup.mem_top g)
  simpa using Nat.card_le_card_of_injective (fun _ : RelativeCocycles H ρ => ()) (fun c d _ =>
    Subtype.ext (funext fun g => (hzero c g).trans (hzero d g).symm))

/-- A normal subgroup of the bottom with nontrivial scalar action
forces all relative cocycles to vanish, even when the bottom is nonnormal. -/
theorem scalar_relative_cocycles_card_le_one_of_active_normal_subgroup
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (H A : Subgroup G) [A.Normal] (hAH : A ≤ H) (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hactive : ∃ h ∈ A, ρ h ≠ 1) :
    Nat.card (RelativeCocycles H ρ) ≤ 1 := by
  obtain ⟨x, hx, hρ⟩ := hactive
  apply scalar_relative_cocycles_card_le_one_of_active_overlap H ρ
  apply top_unique
  intro g _
  exact Subgroup.subset_closure ⟨x, hAH hx, hAH (by simpa using (inferInstance : A.Normal).conj_mem x hx g⁻¹), hρ⟩

/-- A nontrivial scalar action of a normal bottom forces its relative
cocycles to vanish. -/
theorem scalar_relative_cocycles_card_le_one_of_active_normal_bottom
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) [H.Normal] (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hactive : ∃ h ∈ H, ρ h ≠ 1) :
    Nat.card (RelativeCocycles H ρ) ≤ 1 :=
  scalar_relative_cocycles_card_le_one_of_active_normal_subgroup H H le_rfl ρ hactive

/-- The active overlap criterion need only hold inside each projected
overgroup. The quotient comparison itself can have a nonnormal bottom. -/
theorem exact_relative_hom_model_of_active_projected_overlaps
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.card N = p)
    (hmodel : HasExactRelativeHomModel (H.map (QuotientGroup.mk' N)))
    (hgen : let q := QuotientGroup.mk' N
      let S := primeCyclicQuotientExtension N (Fact.out : p.Prime) hN
      let B := H.map q
      let ρ := linearizeZModAction p (quotientConjAction S)
      ∀ J : {J : Subgroup (G ⧸ N) // B ≤ J},
        Subgroup.closure {g : J.val | ∃ x ∈ B.subgroupOf J.val,
          g⁻¹ * x * g ∈ B.subgroupOf J.val ∧ ρ x.val ≠ 1} = ⊤) :
    HasExactRelativeHomModel H := by
  let q := QuotientGroup.mk' N
  by_cases hNH : N ≤ H
  · exact exact_relative_hom_model_of_surjective_map H q (QuotientGroup.mk'_surjective N)
      (by rw [show q.ker = N from QuotientGroup.ker_mk' N]; exact hNH) hmodel
  apply exact_relative_hom_model_of_unit_avoiding_fibers H N hN hNH hmodel
  intro J
  exact (prime_avoiding_fiber_card_le_scalar_cocycles H N hN J.val J.property).trans
    (scalar_relative_cocycles_card_le_one_of_active_overlap _ _ (hgen J))

/-- Nontrivial action of the normal core of the projected bottom is
enough to lift any exact quotient homomorphism comparison. -/
theorem exact_relative_hom_model_of_active_projected_core
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.card N = p)
    (hmodel : HasExactRelativeHomModel (H.map (QuotientGroup.mk' N)))
    (hactive :
      let S := primeCyclicQuotientExtension N (Fact.out : p.Prime) hN
      ∃ b ∈ (H.map (QuotientGroup.mk' N)).normalCore,
        linearizeZModAction p (quotientConjAction S) b ≠ 1) :
    HasExactRelativeHomModel H := by
  apply exact_relative_hom_model_of_active_projected_overlaps H N hN hmodel
  dsimp only
  intro J
  obtain ⟨x, hx, hρ⟩ := hactive
  let B := H.map (QuotientGroup.mk' N)
  have hxB : x ∈ B := B.normalCore_le hx
  apply top_unique
  intro g _
  apply Subgroup.subset_closure
  refine ⟨⟨x, J.property hxB⟩, hxB, ?_, hρ⟩
  apply B.normalCore_le
  change g.val⁻¹ * x * g.val ∈ B.normalCore
  simpa using (inferInstance : B.normalCore.Normal).conj_mem x hx g.val⁻¹

/-- A normal projected bottom with nontrivial scalar action admits an
exact relative homomorphism comparison through a possibly nonsplit prime layer. -/
theorem exact_relative_hom_model_of_active_normal_projected_bottom
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    [(H.map (QuotientGroup.mk' N)).Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.card N = p)
    (hactive :
      let S := primeCyclicQuotientExtension N (Fact.out : p.Prime) hN
      ∃ b ∈ H.map (QuotientGroup.mk' N), linearizeZModAction p (quotientConjAction S) b ≠ 1) :
    HasExactRelativeHomModel H := by
  let B := H.map (QuotientGroup.mk' N)
  apply exact_relative_hom_model_of_active_projected_core H N hN
    (exact_relative_hom_model_of_normal B)
  dsimp only
  rw [Subgroup.normalCore_eq_self]
  exact hactive

/-- If the layer prime is absent from the quotient relative index, a
nontrivial action of the projected bottom gives at most one avoiding lift
in each fiber, even for a nonnormal bottom with trivial core. -/
theorem exact_relative_hom_model_of_active_projected_bottom_of_not_dvd
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.card N = p)
    (hmodel : HasExactRelativeHomModel (H.map (QuotientGroup.mk' N)))
    (hp : ¬ p ∣ (H.map (QuotientGroup.mk' N)).index)
    (hactive :
      let S := primeCyclicQuotientExtension N (Fact.out : p.Prime) hN
      ∃ b ∈ H.map (QuotientGroup.mk' N), linearizeZModAction p (quotientConjAction S) b ≠ 1) :
    HasExactRelativeHomModel H := by
  classical
  let q := QuotientGroup.mk' N
  let B := H.map q
  by_cases hNH : N ≤ H
  · exact exact_relative_hom_model_of_surjective_map H q (QuotientGroup.mk'_surjective N)
      (by rw [show q.ker = N from QuotientGroup.ker_mk' N]; exact hNH) hmodel
  apply exact_relative_hom_model_of_unit_avoiding_fibers H N hN hNH hmodel
  intro J
  have hC : ¬ p ∣ B.relIndex J.val := fun hd => hp (hd.trans (Subgroup.relIndex_dvd_index_of_le J.property))
  have hb := prime_avoiding_fiber_card_le_prime_part_of_active H N hN J.val J.property hactive
  change _ ≤ p ^ (B.relIndex J.val).factorization p at hb
  simpa only [Nat.factorization_eq_zero_of_not_dvd hC, pow_zero] using hb

/-- The nontrivially acting projected bottom removes the extra scalar
parameter. An elementary direct factor in the quotient model then has
enough graphs to absorb all avoiding fibers, even at repeated primes. -/
theorem exact_elementary_prime_model_lift_active_prime
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.card N = p)
    (hmodel : HasExactElementaryPrimeModel (H.map (QuotientGroup.mk' N)) p)
    (hactive :
      let S := primeCyclicQuotientExtension N (Fact.out : p.Prime) hN
      ∃ b ∈ H.map (QuotientGroup.mk' N), linearizeZModAction p (quotientConjAction S) b ≠ 1) :
    HasExactElementaryPrimeModel H p := by
  classical
  let q := QuotientGroup.mk' N
  let B := H.map q
  by_cases hNH : N ≤ H
  · exact exact_elementary_prime_model_of_surjective_map H q (QuotientGroup.mk'_surjective N)
      (by rw [show q.ker = N from QuotientGroup.ker_mk' N]; exact hNH) hmodel
  let hp : p.Prime := Fact.out
  obtain ⟨V, T, _, _, _, _, _, hpT, hT, e, he⟩ := hmodel
  have hdisj := disjoint_avoided_prime_kernel H N hp hN hNH
  have hfib (J : {J : Subgroup (G ⧸ N) // B ≤ J}) :
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map q = J.val ∧ Disjoint K N} ≤
        p ^ (B.relIndex J.val).factorization p :=
    (prime_disjoint_fiber_card_le_avoiding H N hp hN J.val).trans
      (prime_avoiding_fiber_card_le_prime_part_of_active H N hN J.val J.property hactive)
  obtain ⟨hc, i, _, hi⟩ := lift_prime_embedding_of_projected_prime_parts H N hdisj hN hpT hT e
    (fun J => le_of_eq (congrArg (fun n : ℕ => n.factorization p) (he J)).symm) hfib
  exact ⟨V × ZMod p, T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hpT, hc, i, hi he⟩

/-- A comparison at index coprime to p starts an elementary p-factor
model with a trivial elementary factor. -/
theorem exact_elementary_prime_model_of_coprime_index
    {G : Type} [Group G] [Finite G] (H : Subgroup G) {p : ℕ} [Fact p.Prime]
    (hp : p.Coprime H.index) (hmodel : HasExactRelativeHomModel H) :
    HasExactElementaryPrimeModel H p := by
  obtain ⟨T, _, _, hT, e, he, _⟩ := hmodel
  let V := PUnit
  let f : T ≃* Multiplicative V × T := MulEquiv.uniqueProd.symm
  let k := e.trans f.mapSubgroup.toEmbedding
  refine ⟨V, T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hT ▸ hp, (Nat.card_congr f.symm.toEquiv).trans hT, k, ?_⟩
  intro J
  exact (Nat.card_congr ((e J).equivMapOfInjective f.toMonoidHom f.injective).toEquiv).symm.trans (he J)

/-- A tower down to an exact comparison at index coprime to p. Each
step removes a kernel below the bottom or a prime-order kernel that is
central or acted on nontrivially by the projected bottom. -/
def HasElementaryPrimeComparisonTower (p : ℕ) [Fact p.Prime]
    {G : Type} [Group G] [Finite G] : ℕ → Subgroup G → Prop
  | 0, H => p.Coprime H.index ∧ HasExactRelativeHomModel H
  | n + 1, H => ∃ (N : Subgroup G) (_ : N.Normal),
      (N ≤ H ∨ ∃ hN : Nat.card N = p, N ≤ Subgroup.center G ∨
        ∃ b ∈ H.map (QuotientGroup.mk' N),
          linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN)) b ≠ 1) ∧
      HasElementaryPrimeComparisonTower p n (H.map (QuotientGroup.mk' N))

/-- The order-preserving comparison composes along the whole tower,
including repeated noncentral prime layers and nonnormal bottoms. -/
theorem exact_elementary_prime_model_of_tower {p : ℕ} [Fact p.Prime] (n : ℕ)
    {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (ht : HasElementaryPrimeComparisonTower p n H) : HasExactElementaryPrimeModel H p := by
  induction n generalizing G with
  | zero =>
    exact exact_elementary_prime_model_of_coprime_index H ht.1 ht.2
  | succ n ih =>
    obtain ⟨N, _, hstep, hrest⟩ := ht
    let q := QuotientGroup.mk' N
    have hm := ih (H.map q) hrest
    rcases hstep with hN | ⟨hcard, hc | ha⟩
    · exact exact_elementary_prime_model_of_surjective_map H q (QuotientGroup.mk'_surjective N)
        (by rw [show q.ker = N from QuotientGroup.ker_mk' N]; exact hN) hm
    · exact exact_elementary_prime_model_lift_central_prime H N hc hcard hm
    · exact exact_elementary_prime_model_lift_active_prime H N hcard hm ha

/-- The tower comparison implies the subgroup count at the original index. -/
theorem elementary_prime_tower_subgroup_comparison {p : ℕ} [Fact p.Prime] (n : ℕ)
    {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (ht : HasElementaryPrimeComparisonTower p n H) :
    ∃ (T : Type) (_ : Group T), Nat.card T = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup T) := by
  obtain ⟨V, T, _, _, _, _, _, _, hcard, e, _⟩ := exact_elementary_prime_model_of_tower n H ht
  exact ⟨Multiplicative V × T, inferInstance, hcard, Finite.card_le_of_embedding e⟩

/-- Relative cocycles descend through a surjective map when the
coefficient action factors through it and its kernel lies below the bottom. -/
theorem relative_cocycles_card_eq_of_surjective_of_kernel_le
    {G Q F V : Type*} [Group G] [Finite G] [Group Q] [Finite Q]
    [Field F] [AddCommGroup V] [Finite V] [Module F V]
    (H : Subgroup G) (f : G →* Q) (hf : Function.Surjective f)
    (hker : f.ker ≤ H) (τ : Q →* V ≃ₗ[F] V) :
    Nat.card (RelativeCocycles H (τ.comp f)) = Nat.card (RelativeCocycles (H.map f) τ) := by
  classical
  let S := RelativeCocycles H (τ.comp f)
  let T := RelativeCocycles (H.map f) τ
  let g (y : Q) : G := (hf y).choose
  have hg (y : Q) : f (g y) = y := (hf y).choose_spec
  have hconst (c : S) (x y : G) (he : f x = f y) : c.val x = c.val y := by
    have hh : x⁻¹ * y ∈ f.ker := by
      change f (x⁻¹ * y) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    have hc := c.property.1 x (x⁻¹ * y)
    rw [mul_inv_cancel_left, c.property.2 _ (hker hh), map_zero, add_zero] at hc
    exact hc.symm
  let d (c : S) (y : Q) := c.val (g y)
  have hd (c : S) (x : G) : d c (f x) = c.val x :=
    hconst c (g (f x)) x (hg (f x))
  let a (c : S) : T := ⟨d c, ⟨by
    intro x y
    have hxy : d c (x * y) = c.val (g x * g y) := by
      exact hconst c (g (x * y)) (g x * g y) (by rw [hg, map_mul, hg, hg])
    rw [hxy, c.property.1]
    change c.val (g x) + τ (f (g x)) (c.val (g y)) = _
    rw [hg], by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (hd c x).trans (c.property.2 x hx)⟩⟩
  let b (c : T) : S := ⟨c.val ∘ f, ⟨by
    intro x y
    change c.val (f (x * y)) = _
    rw [map_mul, c.property.1]
    rfl, fun x hx => c.property.2 _ ⟨x, hx, rfl⟩⟩⟩
  exact Nat.card_congr
    { toFun := a
      invFun := b
      left_inv := fun c => Subtype.ext (funext fun x => hd c x)
      right_inv := fun c => Subtype.ext (funext fun y => congrArg c.val (hg y)) }

/-- Cocycles on a projected subgroup realize distinct lifts in a split
scalar model. The projected group may be read through the canonical quotient. -/
theorem semidirect_avoiding_fiber_card_ge_cocycles
    {T : Type*} [Group T] [Finite T] {p : ℕ} [Fact p.Prime]
    (τ : T →* ZMod p ≃ₗ[ZMod p] ZMod p) (J : Subgroup T) :
    let D := Multiplicative (ZMod p) ⋊[linearActionMulAut τ] T
    let r : D →* T := SemidirectProduct.rightHom
    let M := r.ker
    let e := QuotientGroup.quotientKerEquivOfSurjective r SemidirectProduct.rightHom_surjective
    Nat.card (RelativeCocycles (⊥ : Subgroup J) (τ.comp J.subtype)) ≤
      Nat.card {L : Subgroup D // L.map (QuotientGroup.mk' M) = J.map e.symm.toMonoidHom ∧ ¬ M ≤ L} := by
  let F := ZMod p
  let D := Multiplicative F ⋊[linearActionMulAut τ] T
  let r : D →* T := SemidirectProduct.rightHom
  let M := r.ker
  let q := QuotientGroup.mk' M
  let e := QuotientGroup.quotientKerEquivOfSurjective r SemidirectProduct.rightHom_surjective
  let S := RelativeCocycles (⊥ : Subgroup J) (τ.comp J.subtype)
  let A := {L : Subgroup D // L.map q = J.map e.symm.toMonoidHom ∧ ¬ M ≤ L}
  let : Finite D := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let f (c : S) : J →* D :=
    { toFun := fun x => ⟨Multiplicative.ofAdd (c.val x), x.val⟩
      map_one' := SemidirectProduct.ext (congrArg Multiplicative.ofAdd (c.property.2 1 (Subgroup.one_mem _))) rfl
      map_mul' := fun x y => SemidirectProduct.ext
        (congrArg Multiplicative.ofAdd (c.property.1 x y)) rfl }
  have hf (c : S) (x : J) : q (f c x) = e.symm x.val := by
    apply e.injective
    change x.val = e (e.symm x.val)
    rw [MulEquiv.apply_symm_apply]
  have hproj (c : S) : (f c).range.map q = J.map e.symm.toMonoidHom := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y.val, y.property, (hf c y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨f c ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hf c ⟨y, hy⟩⟩
  have hav (c : S) : ¬ M ≤ (f c).range := by
    intro h
    have hn : (SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)) : D) ∈ M := rfl
    obtain ⟨x, hx⟩ := h hn
    have hx₀ : x = 1 := Subtype.ext (congrArg SemidirectProduct.right hx)
    rw [hx₀, map_one] at hx
    exact one_ne_zero (congrArg (fun z : D => Multiplicative.toAdd z.left) hx).symm
  let g (c : S) : A := ⟨(f c).range, hproj c, hav c⟩
  have hg : Function.Injective g := by
    intro c d h
    apply Subtype.ext
    funext x
    have he : (f c).range = (f d).range := congrArg Subtype.val h
    obtain ⟨y, hy⟩ := (show f c x ∈ (f d).range from he ▸ ⟨x, rfl⟩)
    have hy' : y = x := Subtype.ext (congrArg SemidirectProduct.right hy)
    rw [hy'] at hy
    exact (congrArg (fun z : D => Multiplicative.toAdd z.left) hy).symm
  exact Finite.card_le_of_embedding ⟨g, hg⟩

/-- On an overgroup of a normal bottom, relative cocycles for an action
factoring through the quotient are exactly the cocycles on its image. -/
theorem relative_cocycles_card_eq_of_normal_bottom
    {G F V : Type*} [Group G] [Finite G] [Field F] [AddCommGroup V]
    [Finite V] [Module F V] (B J : Subgroup G) [B.Normal]
    (τ : (G ⧸ B) →* V ≃ₗ[F] V) :
    let q := QuotientGroup.mk' B
    Nat.card (RelativeCocycles (B.subgroupOf J) ((τ.comp q).comp J.subtype)) =
      Nat.card (RelativeCocycles (⊥ : Subgroup (J.map q)) (τ.comp (J.map q).subtype)) := by
  let q := QuotientGroup.mk' B
  let f := q.subgroupMap J
  have hker : f.ker = B.subgroupOf J := by
    ext x
    change f x = 1 ↔ x.val ∈ B
    rw [← Subtype.coe_inj]
    exact QuotientGroup.eq_one_iff x.val
  have hbot : (B.subgroupOf J).map f = ⊥ := by
    rw [← hker]
    apply le_antisymm _ bot_le
    rintro _ ⟨x, hx, rfl⟩
    exact Subgroup.mem_bot.mpr hx
  change Nat.card (RelativeCocycles (B.subgroupOf J) ((τ.comp (J.map q).subtype).comp f)) = _
  rw [relative_cocycles_card_eq_of_surjective_of_kernel_le _ f (q.subgroupMap_surjective J)
    hker.le, hbot]

/-- If the scalar action descends through a normal projected bottom, the
semidirect model over that quotient matches every avoiding fiber. -/
theorem prime_avoiding_fiber_card_le_quotient_semidirect
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    [(H.map (QuotientGroup.mk' N)).Normal] {p : ℕ} [Fact p.Prime] (hN : Nat.card N = p)
    (J : Subgroup (G ⧸ N)) (hJ : H.map (QuotientGroup.mk' N) ≤ J)
    (τ : ((G ⧸ N) ⧸ H.map (QuotientGroup.mk' N)) →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hτ : τ.comp (QuotientGroup.mk' (H.map (QuotientGroup.mk' N))) =
      linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))) :
    let q := QuotientGroup.mk' N
    let B := H.map q
    let f := QuotientGroup.mk' B
    let T := (G ⧸ N) ⧸ B
    let D := Multiplicative (ZMod p) ⋊[linearActionMulAut τ] T
    let r : D →* T := SemidirectProduct.rightHom
    let M := r.ker
    let e := QuotientGroup.quotientKerEquivOfSurjective r SemidirectProduct.rightHom_surjective
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map q = J ∧ ¬ N ≤ K} ≤
      Nat.card {L : Subgroup D // L.map (QuotientGroup.mk' M) =
        (J.map f).map e.symm.toMonoidHom ∧ ¬ M ≤ L} := by
  refine (prime_avoiding_fiber_card_le_scalar_cocycles H N hN J hJ).trans ?_
  rw [← hτ, relative_cocycles_card_eq_of_normal_bottom]
  exact semidirect_avoiding_fiber_card_ge_cocycles τ _

/-- A possibly nonsplit layer of prime order admits an exact relative
homomorphism model when the projected bottom is normal. -/
theorem exact_relative_hom_model_of_normal_projected_bottom
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    [(H.map (QuotientGroup.mk' N)).Normal] {p : ℕ} [Fact p.Prime] (hN : Nat.card N = p) :
    HasExactRelativeHomModel H := by
  classical
  let q := QuotientGroup.mk' N
  let B := H.map q
  by_cases hNH : N ≤ H
  · exact exact_relative_hom_model_of_surjective_map H q (QuotientGroup.mk'_surjective N)
      (by rw [show q.ker = N from QuotientGroup.ker_mk' N]; exact hNH)
      (exact_relative_hom_model_of_normal B)
  let S := primeCyclicQuotientExtension N (Fact.out : p.Prime) hN
  let ρ := linearizeZModAction p (quotientConjAction S)
  by_cases hactive : ∃ b ∈ B, ρ b ≠ 1
  · exact exact_relative_hom_model_of_active_normal_projected_bottom H N hN hactive
  let T := (G ⧸ N) ⧸ B
  let f := QuotientGroup.mk' B
  let τ : T →* ZMod p ≃ₗ[ZMod p] ZMod p :=
    QuotientGroup.lift B ρ (fun b hb => by
      by_contra hn
      exact hactive ⟨b, hb, hn⟩)
  have hτ : τ.comp f = ρ := rfl
  let C := Multiplicative (ZMod p)
  let D := C ⋊[linearActionMulAut τ] T
  let : Finite D := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let r : D →* T := SemidirectProduct.rightHom
  let M := r.ker
  let u := QuotientGroup.quotientKerEquivOfSurjective r SemidirectProduct.rightHom_surjective
  let s : (D ⧸ M) →* D := SemidirectProduct.inr.comp u.toMonoidHom
  have hs (x : D ⧸ M) : QuotientGroup.mk' M (s x) = x := by
    apply u.injective
    rfl
  let m : M ≃ C :=
    { toFun := fun x => x.val.left
      invFun := fun c => ⟨SemidirectProduct.inl c, rfl⟩
      left_inv := fun x => Subtype.ext (SemidirectProduct.ext rfl (show 1 = x.val.right from x.property.symm))
      right_inv := fun _ => rfl }
  have hM : Nat.card M = p := (Nat.card_congr m).trans (Nat.card_zmod p)
  let e : {J : Subgroup (G ⧸ N) // B ≤ J} ↪ Subgroup T :=
    ⟨fun J => J.val.map f, by
      intro J K h
      have hh := congrArg (Subgroup.comap f) h
      change Subgroup.comap f (J.val.map f) = Subgroup.comap f (K.val.map f) at hh
      apply Subtype.ext
      simpa only [f, QuotientGroup.comap_map_mk', sup_eq_right.mpr J.property,
        sup_eq_right.mpr K.property] using hh⟩
  let k := e.trans u.symm.mapSubgroup.toEmbedding
  refine exact_relative_hom_model_of_split_prime_fiber_comparison H N M (Fact.out : p.Prime)
    hN hM hNH (Nat.card_congr u.toEquiv) k ?_ ?_ ?_ s hs ?_
  · intro J
    have hc : Nat.card (e J) = B.relIndex J.val := by
      change Nat.card (J.val.map f) = _
      rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
    exact (Nat.card_congr ((e J).equivMapOfInjective u.symm.toMonoidHom u.symm.injective).toEquiv).symm.trans hc
  · intro A _ _ J
    let g := f.subgroupMap J.val
    have hk : g.ker ≤ B.subgroupOf J.val := fun x hx =>
      (QuotientGroup.eq_one_iff x.val).mp
        (show f x.val = 1 from congrArg Subtype.val (show g x = 1 from hx))
    have hh := relative_hom_card_le_of_kernel_le (A := A) (B.subgroupOf J.val) g
      (f.subgroupMap_surjective J.val) hk
    let : Finite (e J →* A) := Finite.of_injective (fun φ : e J →* A => (φ : e J → A)) DFunLike.coe_injective
    have hh' : Nat.card {φ : J.val →* A // ∀ x ∈ B.subgroupOf J.val, φ x = 1} ≤
        Nat.card (e J →* A) := hh.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    exact hh'.trans_eq
      (Nat.card_congr ((e J).equivMapOfInjective u.symm.toMonoidHom u.symm.injective).monoidHomCongrLeftEquiv)
  · intro J
    exact prime_avoiding_fiber_card_le_quotient_semidirect H N hN J.val J.property τ hτ
  · intro J
    dsimp only
    intro hc
    let K := J.val.comap q
    let L := (k J).comap (QuotientGroup.mk' M)
    have htriv (t : T) (ht : t ∈ e J) : τ t = 1 := by
      obtain ⟨j, hj, rfl⟩ := ht
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N j
      change (τ.comp f) (q y) = 1
      rw [hτ]
      apply LinearEquiv.ext
      intro v
      let n := Multiplicative.ofAdd v
      have hn : S.inl n ∈ N := by
        have h := S.rightHom_inl n
        exact (QuotientGroup.eq_one_iff (S.inl n)).mp h
      let a : K := ⟨S.inl n, by
        change q (S.inl n) ∈ J.val
        rw [show q (S.inl n) = 1 from S.rightHom_inl n]
        exact J.val.one_mem⟩
      have hcomm := congrArg Subtype.val (Subgroup.mem_center_iff.mp
        (hc (show a ∈ N.subgroupOf K from hn)) (⟨y, hj⟩ : K))
      have hfix : S.conjAct y n = n := by
        apply S.inl_injective
        rw [S.inl_conjAct_comm, show y * S.inl n = S.inl n * y from hcomm, mul_inv_cancel_right]
      have hact : quotientConjAction S (q y) = S.conjAct y := by
        change quotientConjAction S (S.rightHom y) = _
        simp [quotientConjAction]
      change Multiplicative.toAdd (quotientConjAction S (q y) n) = v
      rw [hact, hfix]
      rfl
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hx₀ : (x.val : D).right = 1 := hx
    have hy : (y.val : D).right ∈ e J := by
      obtain ⟨t, ht, he⟩ := y.property
      have hr := congrArg u he
      change u (u.symm t) = (y.val : D).right at hr
      rw [MulEquiv.apply_symm_apply] at hr
      exact hr ▸ ht
    apply Subtype.ext
    apply SemidirectProduct.ext
    · change y.val.left * linearActionMulAut τ y.val.right x.val.left =
        x.val.left * linearActionMulAut τ x.val.right y.val.left
      have hy₀ (c : C) : linearActionMulAut τ y.val.right c = c := by
        change τ y.val.right c = c
        rw [htriv _ hy]
        rfl
      rw [hx₀, map_one, MulAut.one_apply, hy₀, mul_comm]
    · change y.val.right * x.val.right = x.val.right * y.val.right
      rw [hx₀, mul_one, one_mul]

/-- A normal image modulo a prime-order normal subgroup suffices for the
subgroup count of the original interval. -/
theorem prime_layer_comparison_of_normal_projected_bottom
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    [(H.map (QuotientGroup.mk' N)).Normal] {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p) :
    ∃ (T : Type) (_ : Group T), Nat.card T = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup T) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, _, _, hT, e, _, _⟩ := exact_relative_hom_model_of_normal_projected_bottom H N hN
  exact ⟨T, inferInstance, hT, Finite.card_le_of_embedding e⟩

/-- A prime layer with nontrivial projected bottom action can be put before
the upper-central comparison if the normal core acts or the prime is
absent from the remaining relative index. -/
theorem prime_then_upper_central_comparison
    {G : Type} [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    {p : ℕ} [Fact p.Prime] (hN : Nat.card N = p) (n : ℕ)
    (hnormal : let B := H.map (QuotientGroup.mk' N)
      (B.map (QuotientGroup.mk' (Subgroup.upperCentralSeries (G ⧸ N) n))).Normal)
    (hactive : let B := H.map (QuotientGroup.mk' N)
      let S := primeCyclicQuotientExtension N (Fact.out : p.Prime) hN
      let ρ := linearizeZModAction p (quotientConjAction S)
      (∃ b ∈ B.normalCore, ρ b ≠ 1) ∨ (¬ p ∣ B.index) ∧ (∃ b ∈ B, ρ b ≠ 1)) :
    ∃ (T : Type) (_ : Group T), Nat.card T = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup T) := by
  let B := H.map (QuotientGroup.mk' N)
  let : (B.map (QuotientGroup.mk' (Subgroup.upperCentralSeries (G ⧸ N) n))).Normal := hnormal
  have hmodel := exact_relative_hom_model_lift_upper_central_series B n
    (exact_relative_hom_model_of_normal _)
  have h : HasExactRelativeHomModel H := by
    rcases hactive with ha | ⟨hp, ha⟩
    · exact exact_relative_hom_model_of_active_projected_core H N hN hmodel ha
    · exact exact_relative_hom_model_of_active_projected_bottom_of_not_dvd H N hN hmodel hp ha
  obtain ⟨T, _, _, hT, e, _, _⟩ := h
  exact ⟨T, inferInstance, hT, Finite.card_le_of_embedding e⟩

/-- The cocycle fiber bound also fits a model using a different kernel
character whenever the affected source relative index is prime to p. -/
theorem prime_avoiding_fiber_card_le_mixed_scalar
    {G T V : Type} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (H N : Subgroup G) [N.Normal] (hN : Nat.card N = p)
    (J : Subgroup (G ⧸ N)) (hJ : H.map (QuotientGroup.mk' N) ≤ J)
    (χ ψ : T →* (ZMod p)ˣ) (hc : p.Coprime (Nat.card T)) :
    let q := QuotientGroup.mk' N
    let B := H.map q
    let ρ := linearizeZModAction p
      (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let π : D →* T := SemidirectProduct.rightHom
    let σ := (scalarActionOfUnits (V := ZMod p) ψ).comp π
    ∀ K : Subgroup D, Nat.card K = B.relIndex J →
      K.map σ = J.map ρ →
      (χ.comp (K.map π).subtype ≠ ψ.comp (K.map π).subtype → ¬ p ∣ B.relIndex J) →
      Nat.card {L : Subgroup G // H ≤ L ∧ L.map q = J ∧ ¬ N ≤ L} ≤
        Nat.card (RelativeCocycles (⊥ : Subgroup K) (σ.comp K.subtype)) := by
  classical
  dsimp only
  intro K hK hmark hsmall
  let q := QuotientGroup.mk' N
  let B := H.map q
  let ρ := linearizeZModAction p
    (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))
  let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
  let π : D →* T := SemidirectProduct.rightHom
  let σ := (scalarActionOfUnits (V := ZMod p) ψ).comp π
  change _ ≤ Nat.card (RelativeCocycles (⊥ : Subgroup K)
    ((scalarActionOfUnits (V := ZMod p) ψ).comp (π.comp K.subtype)))
  refine (prime_avoiding_fiber_card_le_scalar_cocycles H N hN J hJ).trans ?_
  refine (scalar_relative_cocycles_card_le_prime_part (B.subgroupOf J) (ρ.comp J.subtype)).trans ?_
  rw [scalar_cocycles_card_mixed_subgroup χ ψ hc, hK]
  change (if (∀ b ∈ B.subgroupOf J, ρ b.val = 1) ∧ (∃ j : J, ρ j.val ≠ 1) then p else 1) *
      p ^ (B.relIndex J).factorization p ≤
    (if χ.comp (K.map π).subtype = ψ.comp (K.map π).subtype
      then p ^ (B.relIndex J).factorization p else 1) * (if ∃ x : K, ψ (π x.val) ≠ 1 then p else 1)
  have he : (if χ.comp (K.map π).subtype = ψ.comp (K.map π).subtype
      then p ^ (B.relIndex J).factorization p else 1) = p ^ (B.relIndex J).factorization p := by
    split
    · rfl
    · rename_i h
      rw [Nat.factorization_eq_zero_of_not_dvd (hsmall h), pow_zero]
  rw [he, mul_comm]
  apply Nat.mul_le_mul_left
  split
  · rename_i h
    obtain ⟨j, hj⟩ := h.2
    have hm : ρ j.val ∈ K.map σ := by
      rw [hmark]
      exact ⟨j.val, j.property, rfl⟩
    obtain ⟨x, hx, hx'⟩ := hm
    have ha : ψ (π x) ≠ 1 := by
      intro hψ
      apply hj
      rw [← hx']
      ext z
      change (ψ (π x) : ZMod p) * z = z
      rw [hψ, Units.val_one, one_mul]
    rw [if_pos ⟨⟨x, hx⟩, ha⟩]
  · split
    · exact (Fact.out : p.Prime).one_lt.le
    · rfl

/-- A character change can be lifted where mismatched projections
have no remaining p-part. The resulting order-preserving embedding uses
the split extension with the new character. -/
theorem lift_mixed_scalar_embedding
    {G T V : Type} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (H N : Subgroup G) [N.Normal] (hN : Nat.card N = p) (havoid : ¬ N ≤ H)
    (χ ψ : T →* (ZMod p)ˣ) (hc : p.Coprime (Nat.card T)) :
    let q := QuotientGroup.mk' N
    let B := H.map q
    let ρ := linearizeZModAction p
      (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let π : D →* T := SemidirectProduct.rightHom
    let σ := (scalarActionOfUnits (V := ZMod p) ψ).comp π
    let E := Multiplicative (ZMod p) ⋊[linearActionMulAut σ] D
    Nat.card D = B.index →
    ∀ e : {J : Subgroup (G ⧸ N) // B ≤ J} ↪ Subgroup D,
      (∀ J, Nat.card (e J) = B.relIndex J.val) →
      (∀ J, (e J).map σ = J.val.map ρ) →
      (∀ J, χ.comp ((e J).map π).subtype ≠ ψ.comp ((e J).map π).subtype →
        ¬ p ∣ B.relIndex J.val) →
      Nat.card E = H.index ∧
        ∃ i : {K : Subgroup G // H ≤ K} ↪ Subgroup E,
          ∀ K, Nat.card (i K) = H.relIndex K.val ∧
            (i K).map (SemidirectProduct.rightHom : E →* D) =
              e ⟨K.val.map q, Subgroup.map_mono K.property⟩ := by
  dsimp only
  intro hi e he hm hs
  let C := Multiplicative (ZMod p)
  let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
  let π : D →* T := SemidirectProduct.rightHom
  let σ := (scalarActionOfUnits (V := ZMod p) ψ).comp π
  let E := C ⋊[linearActionMulAut σ] D
  let : Finite D := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let r : E →* D := SemidirectProduct.rightHom
  let M := r.ker
  let u := QuotientGroup.quotientKerEquivOfSurjective r SemidirectProduct.rightHom_surjective
  let m : M ≃ C :=
    { toFun := fun x => x.val.left
      invFun := fun c => ⟨SemidirectProduct.inl c, rfl⟩
      left_inv := fun x => Subtype.ext (SemidirectProduct.ext rfl (show 1 = x.val.right from x.property.symm))
      right_inv := fun _ => rfl }
  have hM : Nat.card M = p := (Nat.card_congr m).trans (Nat.card_zmod p)
  let k := e.trans u.symm.mapSubgroup.toEmbedding
  have hk (J) : Nat.card (k J) = (H.map (QuotientGroup.mk' N)).relIndex J.val :=
    (Nat.card_congr ((e J).equivMapOfInjective u.symm.toMonoidHom u.symm.injective).toEquiv).symm.trans (he J)
  obtain ⟨hE, i, hf⟩ := lift_prime_embedding_of_avoiding_fiber_comparison H N M Fact.out hN hM havoid
    ((Nat.card_congr u.toEquiv).trans hi) k hk (fun J =>
      (prime_avoiding_fiber_card_le_mixed_scalar H N hN J.val J.property χ ψ hc
        (e J) (he J) (hm J) (hs J)).trans (semidirect_avoiding_fiber_card_ge_cocycles σ (e J)))
  have hu : u.toMonoidHom.comp u.symm.toMonoidHom = MonoidHom.id D := by
    ext x : 1
    exact u.apply_symm_apply x
  refine ⟨hE, i, fun K => ⟨(hf K).2.2, ?_⟩⟩
  let J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} :=
    ⟨K.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.property⟩
  have hh := congrArg (Subgroup.map u.toMonoidHom) (hf K).1
  rw [Subgroup.map_map] at hh
  change (i K).map r = ((e J).map u.symm.toMonoidHom).map u.toMonoidHom at hh
  rw [Subgroup.map_map, hu, Subgroup.map_id] at hh
  exact hh

/-- Two consecutive scalar layers combine into one vector space with
the diagonal action of the complement. -/
def mixedScalarLayerMulEquiv
    {T V : Type*} [Group T] [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (χ ψ : T →* (ZMod p)ˣ) :
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let π : D →* T := SemidirectProduct.rightHom
    (Multiplicative (ZMod p) ⋊[linearActionMulAut ((scalarActionOfUnits ψ).comp π)] D) ≃*
      (Multiplicative (ZMod p × V) ⋊[linearActionMulAut
        (prodLinearAction (scalarActionOfUnits ψ) (scalarActionOfUnits χ))] T) where
  toFun x := ⟨Multiplicative.ofAdd (Multiplicative.toAdd x.left, Multiplicative.toAdd x.right.left),
    x.right.right⟩
  invFun x := ⟨Multiplicative.ofAdd (Multiplicative.toAdd x.left).1,
    ⟨Multiplicative.ofAdd (Multiplicative.toAdd x.left).2, x.right⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Two consecutive layers with the same scalar character combine into
one vector space with the same action of the complement. -/
def matchedScalarLayerMulEquiv
    {T V : Type*} [Group T] [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (χ : T →* (ZMod p)ˣ) :
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let π : D →* T := SemidirectProduct.rightHom
    (Multiplicative (ZMod p) ⋊[linearActionMulAut ((scalarActionOfUnits χ).comp π)] D) ≃*
      (Multiplicative (ZMod p × V) ⋊[linearActionMulAut (scalarActionOfUnits χ)] T) :=
  mixedScalarLayerMulEquiv χ χ

/-- A matched scalar quotient model supplies both the prime-part count
and the additional scalar parameter. The lifted embedding preserves
relative indices and the scalar character image on every overgroup. -/
theorem lift_matched_scalar_embedding
    {G T V : Type} [Group G] [Finite G] [Group T] [Finite T]
    [AddCommGroup V] [Finite V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (H N : Subgroup G) [N.Normal] (hN : Nat.card N = p) (havoid : ¬ N ≤ H)
    (χ : T →* (ZMod p)ˣ) (hc : p.Coprime (Nat.card T)) :
    let q := QuotientGroup.mk' N
    let B := H.map q
    let ρ := linearizeZModAction p
      (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let π : D →* T := SemidirectProduct.rightHom
    let σ := (scalarActionOfUnits (V := ZMod p) χ).comp π
    let F := Multiplicative (ZMod p × V) ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let σ' := (scalarActionOfUnits (V := ZMod p) χ).comp
      (SemidirectProduct.rightHom : F →* T)
    Nat.card D = B.index →
    ∀ (e : {J : Subgroup (G ⧸ N) // B ≤ J} ↪ Subgroup D),
      (∀ J, Nat.card (e J) = B.relIndex J.val) →
      (∀ J, (e J).map σ = J.val.map ρ) →
      Nat.card F = H.index ∧
        ∃ i : {K : Subgroup G // H ≤ K} ↪ Subgroup F,
          ∀ K, Nat.card (i K) = H.relIndex K.val ∧ (i K).map σ' = (K.val.map q).map ρ := by
  classical
  let q := QuotientGroup.mk' N
  let B := H.map q
  let ρ := linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))
  let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
  let π : D →* T := SemidirectProduct.rightHom
  let σ := (scalarActionOfUnits (V := ZMod p) χ).comp π
  let E := Multiplicative (ZMod p) ⋊[linearActionMulAut σ] D
  let F := Multiplicative (ZMod p × V) ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
  let σ' := (scalarActionOfUnits (V := ZMod p) χ).comp
    (SemidirectProduct.rightHom : F →* T)
  let r : E →* D := SemidirectProduct.rightHom
  dsimp only
  intro hi e he hmark
  obtain ⟨hE, i, h_i⟩ := lift_mixed_scalar_embedding H N hN havoid χ χ hc hi e he hmark
    (fun _ h => (h rfl).elim)
  let a := matchedScalarLayerMulEquiv (V := V) χ
  let j := i.trans a.mapSubgroup.toEmbedding
  refine ⟨(Nat.card_congr a.symm.toEquiv).trans hE, j, ?_⟩
  intro K
  let J : {J : Subgroup (G ⧸ N) // B ≤ J} := ⟨K.val.map q, Subgroup.map_mono K.property⟩
  refine ⟨(Nat.card_congr ((i K).equivMapOfInjective a.toMonoidHom a.injective).toEquiv).symm.trans
    (h_i K).1, ?_⟩
  have hproj : (i K).map r = e J := (h_i K).2
  change ((i K).map a.toMonoidHom).map σ' = _
  rw [Subgroup.map_map, show σ'.comp a.toMonoidHom = σ.comp r from rfl,
    ← Subgroup.map_map, hproj]
  exact hmark J

/-- An exact relative-index model that also keeps every overgroup's
image under a specified scalar action. -/
def HasMatchedScalarModel
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (H : Subgroup G)
    (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p) : Prop :=
  ∃ (V T : Type) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (_ : Finite V)
    (_ : Group T) (_ : Finite T) (χ : T →* (ZMod p)ˣ),
    let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
    let π : D →* T := SemidirectProduct.rightHom
    p.Coprime (Nat.card T) ∧ Nat.card D = H.index ∧
      ∃ e : {K : Subgroup G // H ≤ K} ↪ Subgroup D,
        ∀ K, Nat.card (e K) = H.relIndex K.val ∧
          (e K).map ((scalarActionOfUnits (V := ZMod p) χ).comp π) = K.val.map ρ

/-- A matched scalar model lifts through a contained kernel when the
specified action descends through the quotient. -/
theorem matched_scalar_model_of_contained_kernel
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ H)
    (ρ : (G ⧸ N) →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hm : HasMatchedScalarModel (H.map (QuotientGroup.mk' N)) ρ) :
    HasMatchedScalarModel H (ρ.comp (QuotientGroup.mk' N)) := by
  let q := QuotientGroup.mk' N
  obtain ⟨V, T, _, _, _, _, _, χ, hc, hT, e, he⟩ := hm
  let k : {K : Subgroup G // H ≤ K} ↪ {J : Subgroup (G ⧸ N) // H.map q ≤ J} :=
    ⟨fun K => ⟨K.val.map q, Subgroup.map_mono K.property⟩, by
      intro K L h
      have hh := congrArg (fun J : {J : Subgroup (G ⧸ N) // H.map q ≤ J} => J.val.comap q) h
      change Subgroup.comap q (K.val.map q) = Subgroup.comap q (L.val.map q) at hh
      apply Subtype.ext
      simpa only [q, QuotientGroup.comap_map_mk', sup_eq_right.mpr (hN.trans K.property),
        sup_eq_right.mpr (hN.trans L.property)] using hh⟩
  have hk : q.ker ≤ H := by rw [show q.ker = N from QuotientGroup.ker_mk' N]; exact hN
  refine ⟨V, T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, χ,
    hc, hT.trans (H.index_map_eq (QuotientGroup.mk'_surjective N) hk), k.trans e, ?_⟩
  intro K
  refine ⟨(he (k K)).1.trans ?_, (he (k K)).2.trans (Subgroup.map_map _ _ _)⟩
  change (H.map q).relIndex (K.val.map q) = _
  rw [Subgroup.relIndex_map_map, sup_eq_left.mpr hk, sup_eq_left.mpr (hk.trans K.property)]

/-- A matched scalar model lifts across an avoided prime layer with
the same character, including when its projected bottom is nonnormal. -/
theorem matched_scalar_model_lift_prime_layer
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (H N : Subgroup G) [N.Normal] (hN : Nat.card N = p)
    (hm : HasMatchedScalarModel (H.map (QuotientGroup.mk' N))
      (linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN)))) :
    HasMatchedScalarModel H ((linearizeZModAction p
      (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN))).comp (QuotientGroup.mk' N)) := by
  by_cases h : N ≤ H
  · exact matched_scalar_model_of_contained_kernel H N h _ hm
  obtain ⟨V, T, _, _, _, _, _, χ, hc, hT, e, he⟩ := hm
  obtain ⟨hF, i, hi⟩ := lift_matched_scalar_embedding H N hN h χ hc hT e
    (fun J => (he J).1) (fun J => (he J).2)
  exact ⟨ZMod p × V, T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    χ, hc, hF, i, fun K => ⟨(hi K).1, (hi K).2.trans (Subgroup.map_map _ _ _)⟩⟩

/-- A normal bottom of coprime index gives a matched scalar model for
any character that factors through its quotient. -/
theorem matched_scalar_model_of_normal_coprime_index
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (H : Subgroup G) [H.Normal]
    (hp : p.Coprime H.index) (χ : (G ⧸ H) →* (ZMod p)ˣ) :
    HasMatchedScalarModel H ((scalarActionOfUnits χ).comp (QuotientGroup.mk' H)) := by
  let q := QuotientGroup.mk' H
  let V := PUnit
  let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] (G ⧸ H)
  let π : D →* (G ⧸ H) := SemidirectProduct.rightHom
  let a : (G ⧸ H) ≃* D :=
    { toFun := SemidirectProduct.inr
      invFun := π
      left_inv := fun _ => rfl
      right_inv := fun x => SemidirectProduct.ext (Subsingleton.elim _ _) rfl
      map_mul' := map_mul SemidirectProduct.inr }
  let e : {K : Subgroup G // H ≤ K} ↪ Subgroup (G ⧸ H) :=
    ⟨fun K => K.val.map q, by
      intro K L h
      have hh := congrArg (Subgroup.comap q) h
      apply Subtype.ext
      simpa only [q, QuotientGroup.comap_map_mk', sup_eq_right.mpr K.property,
        sup_eq_right.mpr L.property] using hh⟩
  refine ⟨V, G ⧸ H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, χ,
    Subgroup.index_eq_card H ▸ hp, (Nat.card_congr a.symm.toEquiv).trans (Subgroup.index_eq_card H).symm,
    e.trans a.mapSubgroup.toEmbedding, ?_⟩
  intro K
  constructor
  · have hh : Nat.card (e K) = H.relIndex K.val := by
      change Nat.card (K.val.map q) = _
      rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
    exact (Nat.card_congr ((e K).equivMapOfInjective a.toMonoidHom a.injective).toEquiv).symm.trans hh
  · let τ := scalarActionOfUnits (V := ZMod p) χ
    change ((K.val.map q).map a.toMonoidHom).map (τ.comp π) = K.val.map (τ.comp q)
    rw [Subgroup.map_map, show (τ.comp π).comp a.toMonoidHom = τ from rfl, Subgroup.map_map]

/-- A prime tower whose avoided layers all read the same scalar action
from its quotients. The terminal interval supplies the initial model. -/
def HasMatchedScalarComparisonTower (p : ℕ) [Fact p.Prime]
    {G : Type} [Group G] [Finite G] : ℕ → Subgroup G → (G →* ZMod p ≃ₗ[ZMod p] ZMod p) → Prop
  | 0, H, ρ => HasMatchedScalarModel H ρ
  | n + 1, H, ρ => ∃ (N : Subgroup G) (_ : N.Normal)
      (τ : (G ⧸ N) →* ZMod p ≃ₗ[ZMod p] ZMod p),
      τ.comp (QuotientGroup.mk' N) = ρ ∧
        (N ≤ H ∨ ∃ hN : Nat.card N = p,
          linearizeZModAction p (quotientConjAction (primeCyclicQuotientExtension N Fact.out hN)) = τ) ∧
        HasMatchedScalarComparisonTower p n (H.map (QuotientGroup.mk' N)) τ

theorem matched_scalar_model_of_tower {p : ℕ} [Fact p.Prime] (n : ℕ)
    {G : Type} [Group G] [Finite G] (H : Subgroup G) (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (ht : HasMatchedScalarComparisonTower p n H ρ) : HasMatchedScalarModel H ρ := by
  induction n generalizing G with
  | zero => exact ht
  | succ n ih =>
    obtain ⟨N, _, τ, rfl, hstep, hrest⟩ := ht
    have hm := ih (H.map (QuotientGroup.mk' N)) τ hrest
    rcases hstep with hN | ⟨hN, hτ⟩
    · exact matched_scalar_model_of_contained_kernel H N hN τ hm
    · rw [← hτ] at hm ⊢
      exact matched_scalar_model_lift_prime_layer H N hN hm

theorem matched_scalar_tower_subgroup_comparison {p : ℕ} [Fact p.Prime] (n : ℕ)
    {G : Type} [Group G] [Finite G] (H : Subgroup G) (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (ht : HasMatchedScalarComparisonTower p n H ρ) :
    ∃ (T : Type) (_ : Group T), Nat.card T = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup T) := by
  obtain ⟨V, T, _, _, _, _, _, χ, _, hcard, e, _⟩ := matched_scalar_model_of_tower n H ρ ht
  let D := Multiplicative V ⋊[linearActionMulAut (scalarActionOfUnits χ)] T
  let : Finite D := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  exact ⟨D, inferInstance, hcard, Finite.card_le_of_embedding e⟩

end LeftToSolve.MO242299
