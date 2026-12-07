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

private def cosetEmbedding {G : Type*} [Group G] (H K : Subgroup G) :
    (K ⧸ H.subgroupOf K) ↪ G ⧸ H where
  toFun := Quotient.map' (fun k : K => (k : G)) (by
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact h)
  inj' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v huv
    have hr : QuotientGroup.leftRel H (u : G) (v : G) := Quotient.exact huv
    apply Quotient.sound
    change QuotientGroup.leftRel (H.subgroupOf K) u v
    rw [QuotientGroup.leftRel_apply] at hr ⊢
    exact hr

/-- The transitive subgroup has the same coset index as the original interval. -/
theorem restrict_index {G : Type*} [Group G] (H P : Subgroup G)
    (hPH : ∀ g : G, ∃ p ∈ P, ∃ h ∈ H, p * h = g) :
    (H.subgroupOf P).index = H.index := by
  let f := cosetEmbedding H P
  have hf : Function.Surjective f := by
    intro a
    refine Quotient.inductionOn a ?_
    intro g
    obtain ⟨p, hp, h, hh, rfl⟩ := hPH g
    refine ⟨QuotientGroup.mk (⟨p, hp⟩ : P), Quotient.sound ?_⟩
    have hx : QuotientGroup.leftRel H p (p * h) := by
      simpa [QuotientGroup.leftRel_apply] using hh
    exact hx
  exact Nat.card_congr (Equiv.ofBijective f ⟨f.injective, hf⟩)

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
  let f := cosetEmbedding H K
  have hle : H.relIndex K ≤ H.index := Nat.card_le_card_of_injective f f.injective
  have hpos : 0 < H.relIndex K := Nat.card_pos
  have heq : H.relIndex K = H.index := le_antisymm hle (Nat.le_of_dvd hpos hdiv)
  let : Fintype (K ⧸ H.subgroupOf K) := Fintype.ofFinite _
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hcard : Fintype.card (K ⧸ H.subgroupOf K) = Fintype.card (G ⧸ H) := by
    change Nat.card (K ⧸ H.subgroupOf K) = Nat.card (G ⧸ H) at heq
    simpa only [Nat.card_eq_fintype_card] using heq
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩).surjective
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


private theorem card_ne_base {α : Type*} [Finite α] (a : α) :
    Nat.card {x : α // x ≠ a} = Nat.card α - 1 := by
  classical
  let : Fintype α := Fintype.ofFinite _
  let : Fintype {x : α // x ≠ a} := Fintype.ofFinite _
  have he := Fintype.card_congr (Equiv.optionSubtypeNe a)
  rw [Fintype.card_option] at he
  simp only [Nat.card_eq_fintype_card]
  omega

/-- At index \(p^2\), there are at most \(p+1\) strict intermediate subgroups. -/
theorem prime_square_middle_bound {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    {p : ℕ} (hp : p.Prime) (hi : H.index = p ^ 2) :
    Nat.card {K : Subgroup G // H < K ∧ K < ⊤} ≤ p + 1 := by
  classical
  let Mid := {K : Subgroup G // H < K ∧ K < ⊤}
  let Base (K : Subgroup G) : K ⧸ H.subgroupOf K := QuotientGroup.mk 1
  let Cosets (K : Mid) := {x : K.val ⧸ H.subgroupOf K.val // x ≠ Base K.val}
  let b : G ⧸ H := QuotientGroup.mk 1
  have idx (K : Mid) : H.relIndex K.val = p := by
    obtain ⟨i, hi2, hik⟩ :=
      (Nat.dvd_prime_pow hp).mp (Subgroup.relIndex_dvd_index_of_le K.property.1.le |>.trans
        (show H.index ∣ p ^ 2 by rw [hi]))
    have h0 : i ≠ 0 := by
      intro h
      have hle : K.val ≤ H := Subgroup.relIndex_eq_one.mp (by simpa [h] using hik)
      exact K.property.1.not_ge hle
    have h2 : i ≠ 2 := by
      intro h
      have hm := Subgroup.relIndex_mul_index K.property.1.le
      rw [hik, h, hi] at hm
      have hk : K.val.index = 1 := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
        simpa using hm
      exact K.property.2.ne (Subgroup.index_eq_one.mp hk)
    have h1 : i = 1 := by omega
    simpa [h1] using hik
  let f (z : Sigma Cosets) : {x : G ⧸ H // x ≠ b} :=
    ⟨cosetEmbedding H z.1.val z.2.val, fun hz =>
      z.2.property ((cosetEmbedding H z.1.val).injective hz)⟩
  have hinj : Function.Injective f := by
    rintro ⟨K, x, hx⟩ ⟨L, y, hy⟩ hxy
    have hm : K.val = L.val := by
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective y
      have he : cosetEmbedding H K.val (QuotientGroup.mk k) =
          cosetEmbedding H L.val (QuotientGroup.mk l) := congrArg Subtype.val hxy
      have hkl : QuotientGroup.leftRel H (k : G) (l : G) := Quotient.exact he
      rw [QuotientGroup.leftRel_apply] at hkl
      have hkin : (k : G) ∈ L.val := by
        have hprod := L.val.mul_mem l.property (L.val.inv_mem (L.property.1.le hkl))
        simpa using hprod
      have hlt : H < K.val ⊓ L.val := by
        refine lt_of_le_of_ne (le_inf K.property.1.le L.property.1.le) ?_
        intro h
        have hkH : (k : G) ∈ H := by
          exact (congrArg (fun S : Subgroup G => (k : G) ∈ S) h).mpr ⟨k.property, hkin⟩
        apply hx
        have hr : QuotientGroup.leftRel (H.subgroupOf K.val) k 1 := by
          rw [QuotientGroup.leftRel_apply]
          change (k : G)⁻¹ * 1 ∈ H
          simpa using H.inv_mem hkH
        exact Quotient.sound hr
      have eq_of_le (M : Mid) (hM : K.val ⊓ L.val ≤ M.val) :
          K.val ⊓ L.val = M.val := by
        have hm := Subgroup.relIndex_mul_relIndex H (K.val ⊓ L.val) M.val hlt.le hM
        have hd := dvd_of_mul_right_eq _ hm
        rw [idx M] at hd
        obtain h | h := (Nat.dvd_prime hp).mp hd
        · exact False.elim (hlt.not_ge (Subgroup.relIndex_eq_one.mp h))
        · rw [h, idx M] at hm
          have hr : (K.val ⊓ L.val).relIndex M.val = 1 := by
            apply Nat.eq_of_mul_eq_mul_left hp.pos
            simpa using hm
          exact le_antisymm hM (Subgroup.relIndex_eq_one.mp hr)
      exact (eq_of_le K inf_le_left).symm.trans (eq_of_le L inf_le_right)
    have hKL : K = L := Subtype.ext hm
    subst L
    congr 1
    exact Subtype.ext ((cosetEmbedding H K.val).injective (congrArg Subtype.val hxy))
  have hcount (K : Mid) : Nat.card (Cosets K) = p - 1 := by
    rw [card_ne_base (Base K.val)]
    exact congrArg (· - 1) (idx K)
  let : Fintype Mid := Fintype.ofFinite _
  let : ∀ K : Mid, Fintype (Cosets K) := fun _ => Fintype.ofFinite _
  have hs : Nat.card (Sigma Cosets) = Nat.card Mid * (p - 1) := by
    simp only [Nat.card_eq_fintype_card] at hcount ⊢
    simp [Fintype.card_sigma, hcount]
  have h := Nat.card_le_card_of_injective f hinj
  rw [hs, card_ne_base b] at h
  change Nat.card Mid * (p - 1) ≤ H.index - 1 at h
  rw [hi] at h
  have hfactor : p ^ 2 - 1 = (p + 1) * (p - 1) := by
    have hp1 := hp.one_lt
    rw [Nat.mul_sub_left_distrib]
    have hr : (p + 1) * p = p ^ 2 + p := by ring
    rw [hr]
    omega
  rw [hfactor] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.sub_pos_of_lt hp.one_lt)


private theorem card_option_eq {α : Type*} [Finite α] :
    Nat.card (Option α) = Nat.card α + 1 := by
  classical
  let : Fintype α := Fintype.ofFinite _
  simp [Nat.card_eq_fintype_card]

private def addEndpoints {α β : Type*} (f : α ↪ β) (lo hi : β)
    (hne : lo ≠ hi) (hlo : ∀ a, f a ≠ lo) (hhi : ∀ a, f a ≠ hi) :
    Option (Option α) ↪ β where
  toFun
    | none => lo
    | some none => hi
    | some (some a) => f a
  inj' := by
    rintro (_ | (_ | a)) (_ | (_ | b)) h
    · rfl
    · exact (hne h).elim
    · exact (hlo b h.symm).elim
    · exact (hne h.symm).elim
    · rfl
    · exact (hhi b h.symm).elim
    · exact (hlo a h).elim
    · exact (hhi a h).elim
    · exact congrArg (fun x => some (some x)) (f.injective h)

private theorem plane_subgroup_lower (p : ℕ) [Fact p.Prime] :
    p + 3 ≤ Nat.card (Subgroup (Multiplicative (ZMod p × ZMod p))) := by
  let F := ZMod p
  let slope (m : F) : F →+ F :=
    { toFun := fun x => x * m
      map_zero' := zero_mul _
      map_add' := fun x y => add_mul x y m }
  let vertical : AddSubgroup (F × F) := (AddMonoidHom.fst F F).ker
  let line : Option F → AddSubgroup (F × F)
    | none => vertical
    | some m => (slope m).graph
  have smem (m : F) : (1, m) ∈ line (some m) := by
    change 1 * m = m
    simp
  have vmem : ((0, 1) : F × F) ∈ line none := rfl
  have vnot (m : F) : ((1, m) : F × F) ∉ line none := by
    change (1 : F) ≠ 0
    exact one_ne_zero
  have snot (m : F) : ((0, 1) : F × F) ∉ line (some m) := by
    change ¬ (0 : F) * m = 1
    simp
  have linj : Function.Injective line := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact (vnot b (h.symm ▸ smem b)).elim
    · exact (vnot a (h ▸ smem a)).elim
    · have hmem : (1, a) ∈ line (some b) := h ▸ smem a
      change 1 * b = a at hmem
      simpa using hmem.symm
  have lbot (m : Option F) : line m ≠ ⊥ := by
    intro h
    cases m with
    | none =>
      have hm := vmem
      rw [h, AddSubgroup.mem_bot] at hm
      exact one_ne_zero (congrArg Prod.snd hm)
    | some m =>
      have hm := smem m
      rw [h, AddSubgroup.mem_bot] at hm
      exact one_ne_zero (congrArg Prod.fst hm)
  have ltop (m : Option F) : line m ≠ ⊤ := by
    intro h
    cases m with
    | none => exact vnot 0 (h.symm ▸ AddSubgroup.mem_top _)
    | some m => exact snot m (h.symm ▸ AddSubgroup.mem_top _)
  let e := addEndpoints (⟨line, linj⟩ : Option F ↪ AddSubgroup (F × F))
    ⊥ ⊤ bot_ne_top lbot ltop
  have hc := Nat.card_le_card_of_injective (AddSubgroup.toSubgroup ∘ e)
    (AddSubgroup.toSubgroup.injective.comp e.injective)
  rw [card_option_eq, card_option_eq, card_option_eq] at hc
  change Nat.card (ZMod p) + 1 + 1 + 1 ≤ _ at hc
  rw [Nat.card_eq_fintype_card, ZMod.card] at hc
  simpa [Nat.add_assoc] using hc

/-- The upstream comparison at the square of a prime. -/
theorem prime_square {G : Type} [Group G] [Finite G] (H : Subgroup G) {p : ℕ}
    (hp : p.Prime) (hi : H.index = p ^ 2) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let Mid := {K : Subgroup G // H < K ∧ K < ⊤}
  let Full := {K : Subgroup G // H ≤ K}
  have hne : H ≠ ⊤ := by
    intro he
    rw [he, Subgroup.index_top] at hi
    have := hp.one_lt
    rw [pow_two] at hi
    nlinarith
  let f : Mid ↪ Full := ⟨fun K => ⟨K.val, K.property.1.le⟩,
    fun _ _ he => Subtype.ext (congrArg (fun K : Full => K.val) he)⟩
  let e := addEndpoints f ⟨H, le_rfl⟩ ⟨⊤, le_top⟩
    (fun he => hne (congrArg Subtype.val he))
    (fun K he => K.property.1.ne (congrArg Subtype.val he).symm)
    (fun K he => K.property.2.ne (congrArg Subtype.val he))
  have hs : Function.Surjective e := by
    intro K
    by_cases hK : K.val = H
    · exact ⟨none, Subtype.ext hK.symm⟩
    by_cases ht : K.val = ⊤
    · exact ⟨some none, Subtype.ext ht.symm⟩
    · exact ⟨some (some ⟨K.val, lt_of_le_of_ne K.property (fun he => hK he.symm),
        lt_of_le_of_ne le_top ht⟩), rfl⟩
  have hc := Nat.card_congr (Equiv.ofBijective e ⟨e.injective, hs⟩)
  rw [card_option_eq, card_option_eq] at hc
  refine ⟨Multiplicative (ZMod p × ZMod p), inferInstance, ?_, ?_⟩
  · change Nat.card (ZMod p × ZMod p) = H.index
    rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, hi, pow_two]
  · change Nat.card Full ≤ _
    rw [← hc]
    have hb : Nat.card Mid ≤ p + 1 := prime_square_middle_bound H hp hi
    have hu : Nat.card Mid + 1 + 1 ≤ p + 3 := by omega
    exact hu.trans (plane_subgroup_lower p)


/-- A surjection whose kernel lies below the bottom preserves every weighted
relative-index sum on the overgroup interval. -/
theorem weighted_relIndex_sum_map_of_ker_le {G Q : Type*} [Group G] [Group Q]
    (H : Subgroup G) (f : G →* Q) (hf : Function.Surjective f) (hk : f.ker ≤ H)
    [Fintype {K : Subgroup G // H ≤ K}] [Fintype {J : Subgroup Q // H.map f ≤ J}]
    (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) =
      ∑ J : {J : Subgroup Q // H.map f ≤ J}, w ((H.map f).relIndex J.val) := by
  let e : {K : Subgroup G // H ≤ K} ≃ {J : Subgroup Q // H.map f ≤ J} :=
    { toFun := fun K => ⟨K.val.map f, Subgroup.map_mono K.property⟩
      invFun := fun J => ⟨J.val.comap f, Subgroup.map_le_iff_le_comap.mp J.property⟩
      left_inv := fun K => Subtype.ext (by
        change (K.val.map f).comap f = K.val
        rw [Subgroup.comap_map_eq, sup_eq_left.mpr (hk.trans K.property)])
      right_inv := fun J => Subtype.ext (Subgroup.map_comap_eq_self_of_surjective hf J.val) }
  have hrank (K : {K : Subgroup G // H ≤ K}) :
      (H.map f).relIndex (e K).val = H.relIndex K.val := by
    change (H.map f).relIndex (K.val.map f) = _
    rw [Subgroup.relIndex_map_map, sup_eq_left.mpr hk, sup_eq_left.mpr (hk.trans K.property)]
  simpa only [Function.comp_apply, hrank] using
    (Equiv.sum_comp e fun J => w ((H.map f).relIndex J.val))

private theorem relIndex_sup_normal {G : Type*} [Group G] (K N : Subgroup G) [N.Normal] :
    K.relIndex (K ⊔ N) = K.relIndex N := by
  rw [← Subgroup.relIndex_subgroupOf (H := K) (show N ≤ K ⊔ N from le_sup_right)]
  symm
  exact restrict_index (K.subgroupOf (K ⊔ N)) (N.subgroupOf (K ⊔ N)) (by
    intro g
    obtain ⟨n, hn, k, hk, he⟩ :=
      Subgroup.mem_sup_of_normal_left.mp (show (g : G) ∈ N ⊔ K from sup_comm K N ▸ g.property)
    exact ⟨⟨n, (show N ≤ K ⊔ N from le_sup_right) hn⟩, hn, ⟨k, (show K ≤ K ⊔ N from le_sup_left) hk⟩, hk, Subtype.ext he⟩)

/-- Relative index in a quotient, with the two factors from the kernel made explicit. -/
theorem quotient_relIndex_mul {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {H K : Subgroup G} (hHK : H ≤ K) :
    (H.map (QuotientGroup.mk' N)).relIndex (K.map (QuotientGroup.mk' N)) * H.relIndex N =
      H.relIndex K * K.relIndex N := by
  rw [Subgroup.relIndex_map_map, QuotientGroup.ker_mk',
    ← relIndex_sup_normal H N, ← relIndex_sup_normal K N]
  calc
    _ = H.relIndex (K ⊔ N) := by
      rw [mul_comm]
      exact Subgroup.relIndex_mul_relIndex H (H ⊔ N) (K ⊔ N) le_sup_left
        (sup_le_sup_right hHK N)
    _ = _ := (Subgroup.relIndex_mul_relIndex H K (K ⊔ N) hHK le_sup_left).symm

open Classical in
/-- A prime-order layer contributes either one or \(p\) to the kernel index. -/
theorem prime_kernel_factor {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (N K : Subgroup G) (hN : Nat.card N = p) :
    K.relIndex N = if N ≤ K then 1 else p := by
  classical
  by_cases h : N ≤ K
  · rw [if_pos h]
    exact Subgroup.relIndex_eq_one.mpr h
  · rw [if_neg h]
    have hd := Subgroup.relIndex_dvd_card K N
    rw [hN] at hd
    exact ((Nat.dvd_prime hp).mp hd).resolve_left (fun h1 => h (Subgroup.relIndex_eq_one.mp h1))

/-- At a prime kernel avoided by the bottom, the relative index drops by that prime
exactly on overgroups containing the kernel. -/
theorem prime_quotient_relIndex {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = p)
    {H K : Subgroup G} (hHK : H ≤ K) (hH : ¬ N ≤ H) :
    (N ≤ K →
      (H.map (QuotientGroup.mk' N)).relIndex (K.map (QuotientGroup.mk' N)) * p =
        H.relIndex K) ∧
    (¬ N ≤ K →
      (H.map (QuotientGroup.mk' N)).relIndex (K.map (QuotientGroup.mk' N)) =
        H.relIndex K) := by
  classical
  have he := quotient_relIndex_mul N hHK
  rw [prime_kernel_factor hp N H hN, if_neg hH, prime_kernel_factor hp N K hN] at he
  constructor
  · intro hK
    simpa [if_pos hK] using he
  · intro hK
    rw [if_neg hK] at he
    exact Nat.eq_of_mul_eq_mul_right hp.pos he

/-- A normal subgroup contained in the bottom can be factored out of the comparison. -/
theorem lift_quotient_comparison {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hNH : N ≤ H)
    (comparison : ∃ (Γ : Type) (_ : Group Γ),
      Nat.card Γ = (H.map (QuotientGroup.mk' N)).index ∧
        Nat.card {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ≤
          Nat.card (Subgroup Γ)) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  obtain ⟨Γ, hΓ, hcard, hsub⟩ := comparison
  have hi : (H.map (QuotientGroup.mk' N)).index = H.index := by
    exact H.index_map_eq (QuotientGroup.mk'_surjective N)
      (by simpa using hNH)
  let f (K : {K : Subgroup G // H ≤ K}) :
      {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} :=
    ⟨K.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.property⟩
  have hf : Function.Injective f := by
    intro K L he
    have hm : K.val.map (QuotientGroup.mk' N) = L.val.map (QuotientGroup.mk' N) :=
      congrArg Subtype.val he
    have hc := congrArg (Subgroup.comap (QuotientGroup.mk' N)) hm
    apply Subtype.ext
    simpa [sup_eq_right.mpr (hNH.trans K.property), sup_eq_right.mpr (hNH.trans L.property)]
      using hc
  exact ⟨Γ, hΓ, hcard.trans hi, (Nat.card_le_card_of_injective f hf).trans hsub⟩


/-- The nontrivial finite \(p\)-group reduction supplies a central layer of order \(p\). -/
theorem exists_central_prime_layer {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    ∃ N : Subgroup G, N ≤ Subgroup.center G ∧ Nat.card N = p := by
  let : Nontrivial (Subgroup.center G) := hG.center_nontrivial
  have hc : IsPGroup p (Subgroup.center G) := hG.to_subgroup _
  obtain ⟨n, hn, hcard⟩ := hc.nontrivial_iff_card.mp inferInstance
  have hdvd : p ∣ Nat.card (Subgroup.center G) := by
    rw [hcard]
    exact dvd_pow_self p (Nat.ne_of_gt hn)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
  let g : G := z
  have hg : orderOf g = p := by
    exact (Subgroup.orderOf_coe z).trans hz
  exact ⟨Subgroup.zpowers g, Subgroup.zpowers_le.mpr z.property,
    (Nat.card_zpowers g).trans hg⟩


/-- An index-\(p^n\) subgroup needs at most \(n\) additional generators. -/
theorem exists_relative_generators {G : Type*} [Group G] [Finite G]
    {p n : ℕ} (hp : p.Prime) (B : Subgroup G) (hi : B.index = p ^ n) :
    ∃ S : Finset G, S.card ≤ n ∧ B ⊔ Subgroup.closure (S : Set G) = ⊤ := by
  classical
  induction n using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases hB : B = ⊤
    · exact ⟨∅, by simp, by simp [hB]⟩
    have hex : ∃ g : G, g ∉ B := by
      by_contra! h
      exact hB (top_unique fun g _ => h g)
    obtain ⟨g, hg⟩ := hex
    let L := B ⊔ Subgroup.closure ({g} : Set G)
    have hBL : B < L := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro he
      have hm : g ∈ L := (show Subgroup.closure ({g} : Set G) ≤ L from le_sup_right)
        (Subgroup.subset_closure (Set.mem_singleton g))
      exact hg ((congrArg (fun K : Subgroup G => g ∈ K) he).mpr hm)
    have hdiv := Subgroup.index_dvd_of_le hBL.le
    rw [hi] at hdiv
    obtain ⟨k, hkn, hk⟩ := (Nat.dvd_prime_pow hp).mp hdiv
    have hlt : k < n := by
      have h := Subgroup.index_strictAnti hBL
      rw [hk, hi] at h
      exact lt_of_not_ge (fun hge => (not_lt_of_ge (Nat.pow_le_pow_right hp.pos hge)) h)
    obtain ⟨S, hSc, hS⟩ := ih k hlt L hk
    refine ⟨insert g S, (Finset.card_insert_le g S).trans (by omega), ?_⟩
    rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, ← sup_assoc]
    exact hS

/-- Homomorphisms trivial on an index-\(p^n\) subgroup number at most \(|A|^n\). -/
theorem relative_hom_card_bound {G A : Type*} [Group G] [Group A] [Finite G] [Finite A]
    {p n : ℕ} (hp : p.Prime) (B : Subgroup G) (hi : B.index = p ^ n) :
    Nat.card {f : G →* A // ∀ g ∈ B, f g = 1} ≤ Nat.card A ^ n := by
  classical
  obtain ⟨S, hSc, hS⟩ := exists_relative_generators hp B hi
  let f (φ : {f : G →* A // ∀ g ∈ B, f g = 1}) (s : S) := φ.val s.val
  have hf : Function.Injective f := by
    intro φ ψ he
    apply Subtype.ext
    have hB : B ≤ φ.val.eqLocus ψ.val := by
      intro g hg
      exact (φ.property g hg).trans (ψ.property g hg).symm
    have hcl : Subgroup.closure (S : Set G) ≤ φ.val.eqLocus ψ.val := by
      rw [Subgroup.closure_le]
      intro s hs
      exact congrFun he (⟨s, hs⟩ : S)
    apply MonoidHom.eq_of_eqOn_top
    show (⊤ : Subgroup G) ≤ φ.val.eqLocus ψ.val
    rw [← hS]
    exact sup_le hB hcl
  have he := Nat.card_le_card_of_injective f hf
  let : Fintype A := Fintype.ofFinite _
  have hcard : Nat.card (S → A) = Nat.card A ^ S.card := by
    simp [Nat.card_eq_fintype_card]
  rw [hcard] at he
  exact he.trans (Nat.pow_le_pow_right Nat.card_pos hSc)


/-- In a split central layer, a subgroup bijective over the quotient is the graph
of a homomorphism, and containing the bottom makes the homomorphism relative. -/
private theorem split_complement_card_bound_of {G A : Type*} [Group G] [Group A] [Finite G] [Finite A]
    (B : Subgroup G) (m : ℕ) (hb : Nat.card {f : G →* A // ∀ g ∈ B, f g = 1} ≤ m) :
    Nat.card {K : Subgroup (G × A) //
      Function.Bijective (Prod.fst ∘ K.subtype) ∧ ∀ g ∈ B, (g, 1) ∈ K} ≤
      m := by
  classical
  let Source := {K : Subgroup (G × A) //
    Function.Bijective (Prod.fst ∘ K.subtype) ∧ ∀ g ∈ B, (g, 1) ∈ K}
  have graph (K : Source) : ∃ f : G →* A, K.val = f.graph :=
    Subgroup.exists_eq_graph K.property.1
  let φ (K : Source) := (graph K).choose
  have hφ (K : Source) : K.val = (φ K).graph := (graph K).choose_spec
  let f (K : Source) : {f : G →* A // ∀ g ∈ B, f g = 1} :=
    ⟨φ K, fun g hg => by
      have hm := K.property.2 g hg
      rw [hφ K] at hm
      exact MonoidHom.mem_graph.mp hm⟩
  have hf : Function.Injective f := by
    intro K L he
    have hm : φ K = φ L := congrArg Subtype.val he
    exact Subtype.ext ((hφ K).trans ((congrArg MonoidHom.graph hm).trans (hφ L).symm))
  let : Finite (G →* A) := Finite.of_injective (fun φ : G →* A => (φ : G → A))
    DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective f hf).trans hb



theorem split_complement_card_bound {G A : Type*} [Group G] [Group A] [Finite G] [Finite A]
    {p n : ℕ} (hp : p.Prime) (B : Subgroup G) (hi : B.index = p ^ n) :
    Nat.card {K : Subgroup (G × A) //
      Function.Bijective (Prod.fst ∘ K.subtype) ∧ ∀ g ∈ B, (g, 1) ∈ K} ≤
      Nat.card A ^ n :=
  split_complement_card_bound_of B _ (relative_hom_card_bound hp B hi)

private noncomputable def centralComplementEquiv {G : Type*} [Group G]
    {N C : Subgroup G} (hN : N ≤ Subgroup.center G) (hC : C.IsComplement' N) :
    C × N ≃* G := by
  let f : C × N →* G :=
    { toFun := fun x => (x.1 : G) * (x.2 : G)
      map_one' := by simp
      map_mul' := by
        intro x y
        change ((x.1 : G) * (y.1 : G)) * ((x.2 : G) * (y.2 : G)) =
          ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G))
        have hc := (Subgroup.mem_center_iff.mp (hN x.2.property)) (y.1 : G)
        calc
          _ = (x.1 : G) * (((y.1 : G) * (x.2 : G)) * (y.2 : G)) := by
            simp only [mul_assoc]
          _ = _ := by rw [hc]; simp only [mul_assoc] }
  exact MulEquiv.ofBijective f hC

private theorem centralComplementEquiv_apply {G : Type*} [Group G]
    {N C : Subgroup G} (hN : N ≤ Subgroup.center G) (hC : C.IsComplement' N)
    (x : C × N) :
    centralComplementEquiv hN hC x = (x.1 : G) * (x.2 : G) := rfl

/-- A reference complement to a central subgroup makes every complement over
the same bottom a graph in one common split model. -/
private theorem central_complement_card_bound_of {G : Type*} [Group G] [Finite G]
    {N C B : Subgroup G} (hN : N ≤ Subgroup.center G) (hC : C.IsComplement' N)
    (m : ℕ)
    (hb : Nat.card {f : C →* N // ∀ g ∈ B.subgroupOf C, f g = 1} ≤ m) :
    Nat.card {K : Subgroup G // K.IsComplement' N ∧ B ≤ K} ≤ m := by
  classical
  let e := centralComplementEquiv hN hC
  have he (x : C × N) : e x = (x.1 : G) * (x.2 : G) :=
    centralComplementEquiv_apply hN hC x
  have hright (z : N) : e.symm z = (1, z) := by
    apply e.injective
    rw [e.apply_symm_apply, he]
    simp
  have hleft (c : C) : e (c, 1) = c := by simp [he]
  let Source := {K : Subgroup G // K.IsComplement' N ∧ B ≤ K}
  let toSplit (K : Source) : Subgroup (C × N) := K.val.map e.symm.toMonoidHom
  have hbij (K : Source) : Function.Bijective (Prod.fst ∘ (toSplit K).subtype) := by
    constructor
    · intro u v huv
      have hu : e u.val ∈ K.val := by
        obtain ⟨k, hk, hku⟩ := u.property
        have hku' : e.symm k = u.val := hku
        rwa [← hku', e.apply_symm_apply]
      have hv : e v.val ∈ K.val := by
        obtain ⟨k, hk, hkv⟩ := v.property
        have hkv' : e.symm k = v.val := hkv
        rwa [← hkv', e.apply_symm_apply]
      let z : N := v.val.2⁻¹ * u.val.2
      have huv' : u.val.1 = v.val.1 := huv
      have hz : v.val * (1, z) = u.val := by
        apply Prod.ext
        · simpa using huv'.symm
        · simp [z]
      have hz' : e v.val * (z : G) = e u.val := by
        calc
          _ = e (v.val * (1, z)) := by
            rw [map_mul, he (1, z)]
            simp
          _ = _ := congrArg e hz
      have hpair := K.property.1.injective
        (a₁ := ((⟨e v.val, hv⟩ : K.val), z))
        (a₂ := ((⟨e u.val, hu⟩ : K.val), 1)) (by simpa using hz')
      have hzu : z = 1 := congrArg Prod.snd hpair
      have hone : (1, (1 : N)) = (1 : C × N) := rfl
      rw [hzu, hone, mul_one] at hz
      exact Subtype.ext hz.symm
    · intro c
      obtain ⟨⟨k, z⟩, hkz⟩ := K.property.1.surjective (c : G)
      have hkz' : (k : G) * (z : G) = (c : G) := hkz
      refine ⟨⟨e.symm k, ⟨k, k.property, rfl⟩⟩, ?_⟩
      change (e.symm (k : G)).1 = c
      have h := congrArg (fun g : G => (e.symm g).1) hkz'
      simpa [map_mul, hright, ← hleft c] using h
  have hbottom (K : Source) : ∀ c ∈ B.subgroupOf C, (c, 1) ∈ toSplit K := by
    intro c hc
    refine ⟨c, K.property.2 hc, ?_⟩
    change e.symm (c : G) = (c, 1)
    rw [← hleft c, e.symm_apply_apply]
  let f (K : Source) : {L : Subgroup (C × N) //
      Function.Bijective (Prod.fst ∘ L.subtype) ∧ ∀ g ∈ B.subgroupOf C, (g, 1) ∈ L} :=
    ⟨toSplit K, hbij K, hbottom K⟩
  have hf : Function.Injective f := by
    intro K L heq
    have hm : K.val.map e.symm.toMonoidHom = L.val.map e.symm.toMonoidHom :=
      congrArg Subtype.val heq
    exact Subtype.ext (Subgroup.map_injective e.symm.injective hm)
  exact (Nat.card_le_card_of_injective f hf).trans
    (split_complement_card_bound_of (B.subgroupOf C) m hb)



theorem central_complement_card_bound {G : Type*} [Group G] [Finite G]
    {N C B : Subgroup G} (hN : N ≤ Subgroup.center G) (hC : C.IsComplement' N)
    {p n : ℕ} (hp : p.Prime) (hi : B.relIndex C = p ^ n) :
    Nat.card {K : Subgroup G // K.IsComplement' N ∧ B ≤ K} ≤ Nat.card N ^ n :=
  central_complement_card_bound_of hN hC _ (relative_hom_card_bound hp (B.subgroupOf C) hi)

universe u

/-- The subgroups in a fixed central quotient fiber that avoid the kernel
are bounded by the relative homomorphism count. -/
private theorem central_quotient_fiber_bound_of {G : Type u} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G)
    (J : Subgroup (G ⧸ N)) (m : ℕ)
    (hb : ∀ (U A : Type u) [Group U] [Group A] [Finite U] [Finite A]
      (B : Subgroup U), B.index = (H.map (QuotientGroup.mk' N)).relIndex J →
      Nat.card A = Nat.card N → Nat.card {f : U →* A // ∀ g ∈ B, f g = 1} ≤ m) :
    Nat.card {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N} ≤ m := by
  classical
  let Source := {K : Subgroup G //
    H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N}
  change Nat.card Source ≤ _
  rcases isEmpty_or_nonempty Source with hE | hne
  · let : IsEmpty Source := hE
    simp
  let C := Classical.choice hne
  let L := J.comap (QuotientGroup.mk' N)
  have hNL : N ≤ L := QuotientGroup.le_comap_mk' N J
  have sup_eq (K : Source) : N ⊔ K.val = L := by
    change N ⊔ K.val = J.comap (QuotientGroup.mk' N)
    exact (QuotientGroup.comap_map_mk' N K.val).symm.trans
      (congrArg (Subgroup.comap (QuotientGroup.mk' N)) K.property.2.1)
  have leL (K : Source) : K.val ≤ L := by rw [← sup_eq K]; exact le_sup_right
  have hcenter : N.subgroupOf L ≤ Subgroup.center L := by
    intro z hz
    apply Subgroup.mem_center_iff.mpr
    intro x
    exact Subtype.ext ((Subgroup.mem_center_iff.mp (hN hz)) x.val)
  have hcomp (K : Source) : (K.val.subgroupOf L).IsComplement' (N.subgroupOf L) := by
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · apply Subgroup.disjoint_def.mpr
      intro x hx hxN
      exact Subtype.ext (Subgroup.disjoint_def.mp K.property.2.2 hx hxN)
    · apply Set.eq_univ_of_forall
      intro x
      have hx : (x : G) ∈ K.val ⊔ N := by
        rw [sup_comm, sup_eq K]
        exact x.property
      obtain ⟨k, hk, z, hz, he⟩ := Subgroup.mem_sup_of_normal_right.mp hx
      exact ⟨⟨k, leL K hk⟩, hk, ⟨z, hNL hz⟩, hz, Subtype.ext he⟩
  have hrank {K : Subgroup G} (hK : Disjoint K N) : K.relIndex N = Nat.card N := by
    rw [← Subgroup.inf_relIndex_right, disjoint_iff.mp hK, Subgroup.relIndex_bot_left]
  have hCindex : (H.subgroupOf L).relIndex (C.val.subgroupOf L) = (H.map (QuotientGroup.mk' N)).relIndex J := by
    rw [Subgroup.relIndex_subgroupOf (leL C)]
    have he := quotient_relIndex_mul N C.property.1
    rw [C.property.2.1, hrank C.property.2.2,
      hrank (C.property.2.2.mono_left C.property.1)] at he
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos he).symm
  let f (K : Source) : {K : Subgroup L //
      K.IsComplement' (N.subgroupOf L) ∧ H.subgroupOf L ≤ K} :=
    ⟨K.val.subgroupOf L, hcomp K, Subgroup.subgroupOf_mono L K.property.1⟩
  have hf : Function.Injective f := by
    intro K M he
    have hm : K.val.subgroupOf L = M.val.subgroupOf L := congrArg Subtype.val he
    have hmap := congrArg (Subgroup.map L.subtype) hm
    rw [Subgroup.map_subgroupOf_eq_of_le (leL K),
      Subgroup.map_subgroupOf_eq_of_le (leL M)] at hmap
    exact Subtype.ext hmap
  have hc : Nat.card (N.subgroupOf L) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNL).toEquiv
  exact (Nat.card_le_card_of_injective f hf).trans
    (central_complement_card_bound_of hcenter (hcomp C) m (hb _ _ _ hCindex hc))




theorem central_quotient_fiber_bound {G : Type u} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G)
    (J : Subgroup (G ⧸ N)) {p n : ℕ} (hp : p.Prime)
    (hi : (H.map (QuotientGroup.mk' N)).relIndex J = p ^ n) :
    Nat.card {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N} ≤ Nat.card N ^ n := by
  apply central_quotient_fiber_bound_of H N hN J
  intro U A _ _ _ _ B hBi hA
  rw [← hA]
  exact relative_hom_card_bound hp B (hBi.trans hi)

/-- Adding the lift containing a prime-order kernel increases the fiber bound by one. -/
private theorem central_prime_quotient_fiber_bound_of {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal]
    (J : Subgroup (G ⧸ N)) {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p)
    (m : ℕ) (hb : Nat.card {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N} ≤ m) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J} ≤ m + 1 := by
  classical
  let Source := {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J}
  let Avoiding := {K : Subgroup G //
    H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N}
  have disj (K : Subgroup G) (hk : ¬ N ≤ K) : Disjoint K N := by
    have hd := Subgroup.card_dvd_of_le (show K ⊓ N ≤ N from inf_le_right)
    rw [hcard] at hd
    obtain ho | he := (Nat.dvd_prime hp).mp hd
    · exact disjoint_iff.mpr (Subgroup.card_eq_one.mp ho)
    · have hNK : K ⊓ N = N := Subgroup.eq_of_le_of_card_ge inf_le_right (hcard.trans he.symm).le
      exact False.elim (hk (hNK ▸ inf_le_left))
  let f (K : Source) : Option Avoiding :=
    if hk : N ≤ K.val then none
    else some ⟨K.val, K.property.1, K.property.2, disj K.val hk⟩
  have hf : Function.Injective f := by
    intro K L he
    by_cases hK : N ≤ K.val <;> by_cases hL : N ≤ L.val
    · apply Subtype.ext
      have hm := congrArg (Subgroup.comap (QuotientGroup.mk' N))
        (K.property.2.trans L.property.2.symm)
      simpa [sup_eq_right.mpr hK, sup_eq_right.mpr hL] using hm
    · simp [f, hK, hL] at he
    · simp [f, hK, hL] at he
    · apply Subtype.ext
      simp [f, hK, hL] at he
      exact congrArg (fun K : Avoiding => K.val) he
  have he := Nat.card_le_card_of_injective f hf
  rw [card_option_eq] at he
  exact he.trans (Nat.add_le_add_right hb 1)



theorem central_prime_quotient_fiber_bound {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G)
    (J : Subgroup (G ⧸ N)) {p n : ℕ} (hp : p.Prime) (hcard : Nat.card N = p)
    (hi : (H.map (QuotientGroup.mk' N)).relIndex J = p ^ n) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J} ≤ p ^ n + 1 :=
  central_prime_quotient_fiber_bound_of H N J hp hcard _
    (by simpa [hcard] using central_quotient_fiber_bound H N hN J hp hi)

abbrev Subspaces (F V : Type*) [Semiring F] [AddCommMonoid V] [Module F V] (m : ℕ) :=
  {W : Submodule F V // Nat.card W = m}

private def graphSpace {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) (f : W →ₗ[F] F) : Submodule F (V × F) :=
  (W.subtype.prod f).range

private theorem graphSpace_projection {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) (f : W →ₗ[F] F) :
    (graphSpace W f).map (LinearMap.fst F V F) = W := by
  rw [graphSpace, ← LinearMap.range_comp, LinearMap.fst_prod]
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact w.property
  · intro hv
    exact ⟨⟨v, hv⟩, rfl⟩

private theorem graphSpace_card {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) (f : W →ₗ[F] F) : Nat.card (graphSpace W f) = Nat.card W := by
  exact Nat.card_congr (LinearEquiv.ofInjective (W.subtype.prod f)
    (fun x y h => Subtype.ext (congrArg Prod.fst h))).toEquiv.symm

private theorem graphSpace_not_vertical {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (W : Submodule F V) (f : W →ₗ[F] F) :
    ((0, 1) : V × F) ∉ graphSpace W f := by
  rintro ⟨w, hw⟩
  have hw0 : w = 0 := Subtype.ext (congrArg Prod.fst hw)
  have he := congrArg Prod.snd hw
  change f w = 1 at he
  rw [hw0, map_zero] at he
  exact zero_ne_one he

private theorem card_linear_functionals {p k : ℕ} [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module (ZMod p) W] [Finite W] (hW : Nat.card W = p ^ k) :
    Nat.card (W →ₗ[ZMod p] ZMod p) = p ^ k := by
  classical
  let : Fintype W := Fintype.ofFinite _
  have hdim : Module.finrank (ZMod p) W = k := by
    have hc : Nat.card W = p ^ Module.finrank (ZMod p) W := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have he := hc.symm.trans hW
    exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) he
  rw [← Nat.card_congr ((Module.finBasis (ZMod p) W).constr (ZMod p)).toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card, hdim]

private def graphEmbedding {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (m : ℕ) :
    (Σ W : Subspaces F V m, W.val →ₗ[F] F) ↪ Subspaces F (V × F) m where
  toFun z := ⟨graphSpace z.1.val z.2, (graphSpace_card z.1.val z.2).trans z.1.property⟩
  inj' := by
    rintro ⟨W, f⟩ ⟨U, g⟩ h
    have he : graphSpace W.val f = graphSpace U.val g :=
      congrArg (fun z : Subspaces F (V × F) m => z.val) h
    have hWU : W = U := by
      apply Subtype.ext
      rw [← graphSpace_projection W.val f, ← graphSpace_projection U.val g, he]
    subst U
    congr 1
    ext x
    have hx : (x.val, f x) ∈ graphSpace W.val g := he ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    have hyx : y = x := Subtype.ext (congrArg Prod.fst hy)
    subst y
    exact (congrArg Prod.snd hy).symm

private def cylinderEmbedding {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (m q : ℕ) (hq : m * Nat.card F = q) : Subspaces F V m ↪ Subspaces F (V × F) q where
  toFun W := ⟨W.val.prod ⊤, by
    let e : (W.val.prod (⊤ : Submodule F F)) ≃ W.val × F :=
      { toFun := fun x => (⟨x.val.1, x.property.1⟩, x.val.2)
        invFun := fun x => ⟨(x.1.val, x.2), x.1.property, Submodule.mem_top⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, W.property, hq]⟩
  inj' := by
    intro W U h
    have he : W.val.prod (⊤ : Submodule F F) = U.val.prod ⊤ :=
      congrArg (fun z : Subspaces F (V × F) q => z.val) h
    apply Subtype.ext
    rw [← Submodule.prod_map_fst W.val (⊤ : Submodule F F),
      ← Submodule.prod_map_fst U.val (⊤ : Submodule F F), he]

/-- The elementary lower recurrence can restrict to an arbitrary
property of the projection onto the old coordinates. -/
theorem elementary_successor_rank_lower_where {p : ℕ} [Fact p.Prime] (k : ℕ)
    (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (P : Submodule (ZMod p) V → Prop) :
    Nat.card {W : Subspaces (ZMod p) V (p ^ (k + 1)) // P W.val} * p ^ (k + 1) +
        Nat.card {W : Subspaces (ZMod p) V (p ^ k) // P W.val} ≤
      Nat.card {W : Subspaces (ZMod p) (V × ZMod p) (p ^ (k + 1)) //
        P (W.val.map (LinearMap.fst (ZMod p) V (ZMod p)))} := by
  classical
  let F := ZMod p
  let G := {W : Subspaces F V (p ^ (k + 1)) // P W.val}
  let C := {W : Subspaces F V (p ^ k) // P W.val}
  let Target := {W : Subspaces F (V × F) (p ^ (k + 1)) // P (W.val.map (LinearMap.fst F V F))}
  let graph := graphEmbedding (F := F) (V := V) (p ^ (k + 1))
  have hcard : Nat.card F = p := by simp [F, Nat.card_eq_fintype_card, ZMod.card]
  let cyl := cylinderEmbedding (F := F) (V := V) (p ^ k) (p ^ (k + 1)) (by rw [hcard, ← pow_succ])
  have hcyl (W : C) : ((cyl W.val).val : Submodule F (V × F)) = W.val.val.prod ⊤ := rfl
  let fg (z : Σ W : G, W.val.val →ₗ[F] F) : Target :=
    ⟨graph ⟨z.1.val, z.2⟩, by
      change P ((graphSpace z.1.val.val z.2).map (LinearMap.fst F V F))
      rw [graphSpace_projection]
      exact z.1.property⟩
  let fc (W : C) : Target := ⟨cyl W.val, by
    rw [hcyl, Submodule.prod_map_fst]
    exact W.property⟩
  let f : (Σ W : G, W.val.val →ₗ[F] F) ⊕ C → Target := Sum.elim fg fc
  have hfg : Function.Injective fg := by
    intro x y he
    have hh := graph.injective (congrArg Subtype.val he)
    have hxy : x.1 = y.1 := Subtype.ext (congrArg Sigma.fst hh)
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    dsimp at hxy
    subst y₁
    exact congrArg (Sigma.mk x₁) (Sigma.mk.inj_iff.mp hh).2.eq
  have hfc : Function.Injective fc := fun _ _ he => Subtype.ext (cyl.injective (congrArg Subtype.val he))
  have hdis (g : Σ W : G, W.val.val →ₗ[F] F) (w : C) : fg g ≠ fc w := by
    intro he
    have h := congrArg (fun z : Target => z.val.val) he
    change graphSpace g.1.val.val g.2 = (cyl w.val).val at h
    rw [hcyl] at h
    exact graphSpace_not_vertical g.1.val.val g.2
      (h.symm ▸ (show ((0, 1) : V × F) ∈ w.val.val.prod ⊤ from
        ⟨w.val.val.zero_mem, Submodule.mem_top⟩))
  have hf : Function.Injective f := by
    rintro (g | w) (g' | w') he
    · exact congrArg Sum.inl (hfg he)
    · exact (hdis g w' he).elim
    · exact (hdis g' w he.symm).elim
    · exact congrArg Sum.inr (hfc he)
  let : Fintype G := Fintype.ofFinite _
  let : ∀ W : G, Finite (W.val.val →ₗ[F] F) := fun W =>
    Finite.of_injective (fun φ : W.val.val →ₗ[F] F => (φ : W.val.val → F)) DFunLike.coe_injective
  have hs : Nat.card (Σ W : G, W.val.val →ₗ[F] F) = Nat.card G * p ^ (k + 1) := by
    have hW (W : G) : Nat.card (W.val.val →ₗ[F] F) = p ^ (k + 1) :=
      card_linear_functionals W.val.property
    rw [Nat.card_sigma]
    simp only [hW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rfl
  have hb := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, hs] at hb
  exact hb

/-- Extending an elementary abelian group by one coordinate supplies \(p^{k+1}\)
graphs per subspace of rank \(k+1\), and one cylinder per subspace of rank \(k\). -/
theorem elementary_successor_rank_lower {p : ℕ} [Fact p.Prime] (k : ℕ)
    (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Nat.card (Subspaces (ZMod p) V (p ^ (k + 1))) * p ^ (k + 1) +
        Nat.card (Subspaces (ZMod p) V (p ^ k)) ≤
      Nat.card (Subspaces (ZMod p) (V × ZMod p) (p ^ (k + 1))) := by
  have h := elementary_successor_rank_lower_where (p := p) k V (fun _ => True)
  simpa only [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => True.intro))] using h

/-- For the character on the new coordinate, the active subspaces include
the nonzero graphs on the higher rank and all cylinders on the lower rank. -/
theorem elementary_active_successor_rank_lower {p : ℕ} [Fact p.Prime] (k : ℕ)
    (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Nat.card (Subspaces (ZMod p) V (p ^ (k + 1))) * (p ^ (k + 1) - 1) +
        Nat.card (Subspaces (ZMod p) V (p ^ k)) ≤
      Nat.card {W : Subspaces (ZMod p) (V × ZMod p) (p ^ (k + 1)) //
        ¬ W.val ≤ (LinearMap.snd (ZMod p) V (ZMod p)).ker} := by
  classical
  let F := ZMod p
  let G := Subspaces F V (p ^ (k + 1))
  let C := Subspaces F V (p ^ k)
  let A (W : G) := {φ : W.val →ₗ[F] F // φ ≠ 0}
  let Target := {W : Subspaces F (V × F) (p ^ (k + 1)) //
    ¬ W.val ≤ (LinearMap.snd F V F).ker}
  let graph := graphEmbedding (F := F) (V := V) (p ^ (k + 1))
  have hcard : Nat.card F = p := by simp [F, Nat.card_eq_fintype_card, ZMod.card]
  let cyl := cylinderEmbedding (F := F) (V := V) (p ^ k) (p ^ (k + 1)) (by rw [hcard, ← pow_succ])
  have hcyl (W : C) : ((cyl W).val : Submodule F (V × F)) = W.val.prod ⊤ := rfl
  let fg (z : Σ W : G, A W) : Target := ⟨graph ⟨z.1, z.2.val⟩, by
    intro h
    apply z.2.property
    ext x
    have hx : (x.val, z.2.val x) ∈ graphSpace z.1.val z.2.val := ⟨x, rfl⟩
    exact LinearMap.mem_ker.mp (h hx)⟩
  let fc (W : C) : Target := ⟨cyl W, by
    intro h
    have hm : ((0, 1) : V × F) ∈ (cyl W).val := by
      rw [hcyl]
      exact ⟨W.val.zero_mem, Submodule.mem_top⟩
    exact one_ne_zero (show (1 : F) = 0 from LinearMap.mem_ker.mp (h hm))⟩
  have hfg : Function.Injective fg := by
    rintro ⟨W, φ⟩ ⟨U, ψ⟩ h
    have hh := graph.injective (congrArg Subtype.val h)
    have hWU : W = U := congrArg Sigma.fst hh
    subst U
    exact congrArg (Sigma.mk W) (Subtype.ext (Sigma.mk.inj_iff.mp hh).2.eq)
  have hfc : Function.Injective fc := fun _ _ he => cyl.injective (congrArg Subtype.val he)
  have hdis (g : Σ W : G, A W) (w : C) : fg g ≠ fc w := by
    intro he
    have h := congrArg (fun z : Target => z.val.val) he
    change graphSpace g.1.val g.2.val = (cyl w).val at h
    rw [hcyl] at h
    exact graphSpace_not_vertical g.1.val g.2.val
      (h.symm ▸ (show ((0, 1) : V × F) ∈ w.val.prod ⊤ from
        ⟨w.val.zero_mem, Submodule.mem_top⟩))
  let f : (Σ W : G, A W) ⊕ C → Target := Sum.elim fg fc
  have hf : Function.Injective f := by
    rintro (g | w) (g' | w') he
    · exact congrArg Sum.inl (hfg he)
    · exact (hdis g w' he).elim
    · exact (hdis g' w he.symm).elim
    · exact congrArg Sum.inr (hfc he)
  let : Fintype G := Fintype.ofFinite _
  let : ∀ W : G, Finite (W.val →ₗ[F] F) := fun W =>
    Finite.of_injective (fun φ : W.val →ₗ[F] F => (φ : W.val → F)) DFunLike.coe_injective
  have hW (W : G) : Nat.card (A W) = p ^ (k + 1) - 1 := by
    have h := Nat.card_congr (Equiv.optionSubtypeNe (0 : W.val →ₗ[F] F))
    have hOne : Nat.card (PUnit : Type) = 1 := Nat.card_unique
    change Nat.card (Option (A W)) = _ at h
    rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0} (A W)), Nat.card_sum, hOne,
      card_linear_functionals W.property] at h
    omega
  have hs : Nat.card (Σ W : G, A W) = Nat.card G * (p ^ (k + 1) - 1) := by
    rw [Nat.card_sigma]
    simp only [hW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rfl
  have hb := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, hs] at hb
  exact hb

abbrev RelativeRank {G : Type*} [Group G] (H : Subgroup G) (m : ℕ) :=
  {K : Subgroup G // H ≤ K ∧ H.relIndex K = m}

private theorem finite_fiber_card_bound {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (m : ℕ) (h : ∀ b, Nat.card {a // f a = b} ≤ m) :
    Nat.card α ≤ Nat.card β * m := by
  classical
  let : Fintype β := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  calc
    _ ≤ ∑ _ : β, m := Finset.sum_le_sum (fun b _ => h b)
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- The central-layer rank recurrence also holds for any property
defined on the projected subgroup. -/
theorem central_successor_rank_upper_where {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G) (hHN : ¬ N ≤ H)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) (k : ℕ)
    (P : Subgroup (G ⧸ N) → Prop) :
    Nat.card {K : RelativeRank H (p ^ (k + 1)) // P (K.val.map (QuotientGroup.mk' N))} ≤
      Nat.card {J : RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ (k + 1)) // P J.val} * p ^ (k + 1) +
        Nat.card {J : RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ k) // P J.val} := by
  classical
  let A := {K : RelativeRank H (p ^ (k + 1)) // P (K.val.map (QuotientGroup.mk' N))}
  let Avoid := {K : A // ¬ N ≤ K.val.val}
  let Contain := {K : A // N ≤ K.val.val}
  let High := {J : RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ (k + 1)) // P J.val}
  let Low := {J : RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ k) // P J.val}
  let fa (K : Avoid) : High :=
    ⟨⟨K.val.val.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.val.val.property.1,
      ((prime_quotient_relIndex hp N hcard K.val.val.property.1 hHN).2 K.property).trans
        K.val.val.property.2⟩, K.val.property⟩
  let fc (K : Contain) : Low :=
    ⟨⟨K.val.val.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.val.val.property.1, by
      have he := ((prime_quotient_relIndex hp N hcard K.val.val.property.1 hHN).1 K.property).trans
        K.val.val.property.2
      exact Nat.eq_of_mul_eq_mul_right hp.pos (he.trans (pow_succ p k))⟩, K.val.property⟩
  have hc : Function.Injective fc := by
    intro K L he
    have hm := congrArg (fun J : Low => J.val.val) he
    have hr := congrArg (Subgroup.comap (QuotientGroup.mk' N)) hm
    change Subgroup.comap (QuotientGroup.mk' N) (K.val.val.val.map (QuotientGroup.mk' N)) =
      Subgroup.comap (QuotientGroup.mk' N) (L.val.val.val.map (QuotientGroup.mk' N)) at hr
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simpa [sup_eq_right.mpr K.property, sup_eq_right.mpr L.property] using hr
  have ha (J : High) : Nat.card {K // fa K = J} ≤ p ^ (k + 1) := by
    let T := {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val.val ∧ Disjoint K N}
    have hd (K : Avoid) : Disjoint K.val.val.val N := by
      have h := Subgroup.card_dvd_of_le (show K.val.val.val ⊓ N ≤ N from inf_le_right)
      rw [hcard] at h
      obtain ho | he := (Nat.dvd_prime hp).mp h
      · exact disjoint_iff.mpr (Subgroup.card_eq_one.mp ho)
      · have hNK : K.val.val.val ⊓ N = N :=
          Subgroup.eq_of_le_of_card_ge inf_le_right (hcard.trans he.symm).le
        exact False.elim (K.property (hNK.symm.le.trans inf_le_left))
    let g (K : {K // fa K = J}) : T :=
      ⟨K.val.val.val.val, K.val.val.val.property.1, congrArg (fun j : High => j.val.val) K.property,
        hd K.val⟩
    have hg : Function.Injective g := fun _ _ he =>
      Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : T => z.val) he))))
    have hh := central_quotient_fiber_bound H N hN J.val.val hp J.val.property.2
    rw [hcard] at hh
    exact (Nat.card_le_card_of_injective g hg).trans hh
  have he : Nat.card A = Nat.card Avoid + Nat.card Contain := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun K : A => ¬ N ≤ K.val.val)), Nat.card_sum]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => not_not))
  rw [he]
  exact Nat.add_le_add (finite_fiber_card_bound fa _ ha) (Nat.card_le_card_of_injective fc hc)

/-- At each positive rank the central quotient gives the same two-term upper
recurrence as the elementary abelian model's lower recurrence. -/
theorem central_successor_rank_upper {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G) (hHN : ¬ N ≤ H)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) (k : ℕ) :
    Nat.card (RelativeRank H (p ^ (k + 1))) ≤
      Nat.card (RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ (k + 1))) * p ^ (k + 1) +
        Nat.card (RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ k)) := by
  have h := central_successor_rank_upper_where H N hN hHN hp hcard k (fun _ => True)
  simpa only [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => True.intro))] using h

/-- A normal quotient below the bottom preserves the rank bound
restricted to any property of the projected subgroup. -/
theorem relative_rank_quotient_le_where {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hNH : N ≤ H) (m : ℕ)
    (P : Subgroup (G ⧸ N) → Prop) :
    Nat.card {K : RelativeRank H m // P (K.val.map (QuotientGroup.mk' N))} ≤
      Nat.card {J : RelativeRank (H.map (QuotientGroup.mk' N)) m // P J.val} := by
  let f (K : {K : RelativeRank H m // P (K.val.map (QuotientGroup.mk' N))}) :
      {J : RelativeRank (H.map (QuotientGroup.mk' N)) m // P J.val} :=
    ⟨⟨K.val.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.val.property.1, by
      rw [Subgroup.relIndex_map_map, QuotientGroup.ker_mk', sup_eq_left.mpr hNH,
        sup_eq_left.mpr (hNH.trans K.val.property.1)]
      exact K.val.property.2⟩, K.property⟩
  apply Nat.card_le_card_of_injective f
  intro K L he
  have hm := congrArg (fun J : {J : RelativeRank (H.map (QuotientGroup.mk' N)) m // P J.val} => J.val.val) he
  have hc := congrArg (Subgroup.comap (QuotientGroup.mk' N)) hm
  change Subgroup.comap (QuotientGroup.mk' N) (K.val.val.map (QuotientGroup.mk' N)) =
    Subgroup.comap (QuotientGroup.mk' N) (L.val.val.map (QuotientGroup.mk' N)) at hc
  apply Subtype.ext
  apply Subtype.ext
  simpa [sup_eq_right.mpr (hNH.trans K.val.property.1), sup_eq_right.mpr (hNH.trans L.val.property.1)]
    using hc

/-- When the normal kernel lies below the bottom, each relative rank embeds
without change in the quotient. -/
theorem relative_rank_quotient_le {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hNH : N ≤ H) (m : ℕ) :
    Nat.card (RelativeRank H m) ≤
      Nat.card (RelativeRank (H.map (QuotientGroup.mk' N)) m) := by
  have h := relative_rank_quotient_le_where H N hNH m (fun _ => True)
  simpa only [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => True.intro))] using h

private theorem subspaces_le_of_equiv {F V W : Type*} [Field F]
    [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W] [Finite W]
    (e : V ≃ₗ[F] W) (m : ℕ) :
    Nat.card (Subspaces F V m) ≤ Nat.card (Subspaces F W m) := by
  let f (U : Subspaces F V m) : Subspaces F W m :=
    ⟨U.val.map e.toLinearMap, by
      have he := Nat.card_congr (LinearEquiv.ofInjective
        (e.toLinearMap.comp U.val.subtype) (e.injective.comp Subtype.coe_injective)).toEquiv
      rw [LinearMap.range_comp, Submodule.range_subtype] at he
      exact he.symm.trans U.property⟩
  apply Nat.card_le_card_of_injective f
  intro U T he
  apply Subtype.ext
  exact (Submodule.orderIsoMapComap e).injective (congrArg (fun Z : Subspaces F W m => Z.val) he)

private def splitCoordinates (F : Type*) [Field F] (a : ℕ) :
    (Fin (a + 1) → F) ≃ₗ[F] (Fin a → F) × F :=
  { Fin.succFunEquiv F a with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Extending the unmarked coordinates leaves the last, marked coordinate
unchanged in the elementary lower rank recurrence. -/
theorem elementary_marked_successor_rank_lower {p : ℕ} [Fact p.Prime] (b k : ℕ) (c : Bool) :
    let F := ZMod p
    let V := (Fin b → F) × F
    let W := (Fin (b + 1) → F) × F
    let K := (LinearMap.snd F (Fin b → F) F).ker
    let K' := (LinearMap.snd F (Fin (b + 1) → F) F).ker
    Nat.card {U : Subspaces F V (p ^ (k + 1)) // (U.val ≤ K ↔ c = true)} * p ^ (k + 1) +
        Nat.card {U : Subspaces F V (p ^ k) // (U.val ≤ K ↔ c = true)} ≤
      Nat.card {U : Subspaces F W (p ^ (k + 1)) // (U.val ≤ K' ↔ c = true)} := by
  let F := ZMod p
  let U := Fin b → F
  let V := U × F
  let W := (Fin (b + 1) → F) × F
  let K := (LinearMap.snd F U F).ker
  let K' := (LinearMap.snd F (Fin (b + 1) → F) F).ker
  let e : (V × F) ≃ₗ[F] W :=
    (LinearEquiv.prodAssoc F U F F).trans
      (((LinearEquiv.refl F U).prodCongr (LinearEquiv.prodComm F F F)).trans
        ((LinearEquiv.prodAssoc F U F F).symm.trans
          ((splitCoordinates F b).symm.prodCongr (LinearEquiv.refl F F))))
  have he (D : Submodule F (V × F)) :
      D.map e.toLinearMap ≤ K' ↔ D.map (LinearMap.fst F V F) ≤ K := by
    rw [Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
    rfl
  refine (elementary_successor_rank_lower_where (p := p) k V (fun D => D ≤ K ↔ c = true)).trans ?_
  let f (D : {U : Subspaces F (V × F) (p ^ (k + 1)) //
        (U.val.map (LinearMap.fst F V F) ≤ K ↔ c = true)}) :
      {U : Subspaces F W (p ^ (k + 1)) // (U.val ≤ K' ↔ c = true)} :=
    ⟨⟨D.val.val.map e.toLinearMap,
      (Nat.card_congr (Submodule.equivMapOfInjective e.toLinearMap e.injective D.val.val).symm.toEquiv).trans
        D.val.property⟩, (he D.val.val).trans D.property⟩
  apply Nat.card_le_card_of_injective f
  intro X Y hh
  exact Subtype.ext (Subtype.ext (Submodule.map_injective_of_injective e.injective
    (congrArg (fun z => z.val.val) hh)))

private theorem rank_zero_le {G F V : Type*} [Group G] [Field F] [AddCommGroup V]
    [Module F V] [Finite V] (H : Subgroup G) :
    Nat.card (RelativeRank H 1) ≤ Nat.card (Subspaces F V 1) := by
  have he (K : RelativeRank H 1) : K.val = H :=
    le_antisymm (Subgroup.relIndex_eq_one.mp K.property.2) K.property.1
  let z : Subspaces F V 1 := ⟨⊥, Nat.card_unique⟩
  exact Nat.card_le_card_of_injective (fun _ => z)
    (fun K L _ => Subtype.ext ((he K).trans (he L).symm))

/-- At each relative rank, an interval in a finite \(p\)-group is bounded by the
subspaces of that rank in an elementary abelian group of order equal to the index. -/
theorem pgroup_rank_comparison {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [Finite G] (hG : IsPGroup p G) (H : Subgroup G) {a : ℕ} (hi : H.index = p ^ a)
    (k : ℕ) :
    Nat.card (RelativeRank H (p ^ k)) ≤
      Nat.card (Subspaces (ZMod p) (Fin a → ZMod p) (p ^ k)) := by
  have hp : p.Prime := Fact.out
  suffices aux : ∀ s : ℕ, ∀ {U : Type u} [Group U] [Finite U],
      Nat.card U = s → IsPGroup p U → ∀ (B : Subgroup U) (b : ℕ),
      B.index = p ^ b → ∀ j : ℕ, Nat.card (RelativeRank B (p ^ j)) ≤
        Nat.card (Subspaces (ZMod p) (Fin b → ZMod p) (p ^ j)) by
    exact aux (Nat.card G) rfl hG H a hi k
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro U _ _ hsize hU B b hB j
    cases j with
    | zero => simpa only [pow_zero] using (rank_zero_le (F := ZMod p) (V := Fin b → ZMod p) B)
    | succ j =>
      cases b with
      | zero =>
        have htop : B = ⊤ := Subgroup.index_eq_one.mp (by simpa using hB)
        have hE : IsEmpty (RelativeRank B (p ^ (j + 1))) := ⟨fun K => by
          have hKB : K.val ≤ B := le_top.trans htop.symm.le
          have he := (Subgroup.relIndex_eq_one.mpr hKB).symm.trans K.property.2
          exact (Nat.ne_of_lt (by
            have hh := Nat.pow_lt_pow_right hp.one_lt (Nat.succ_pos j)
            simpa using hh)) he⟩
        let : IsEmpty (RelativeRank B (p ^ (j + 1))) := hE
        simp
      | succ b =>
        have hBt : B ≠ ⊤ := by
          intro h
          have he := (Subgroup.index_eq_one.mpr h).symm.trans hB
          exact (Nat.ne_of_lt (by
            have hh := Nat.pow_lt_pow_right hp.one_lt (Nat.succ_pos b)
            simpa using hh)) he
        have hne : ∃ g : U, g ∉ B := by
          by_contra! h
          exact hBt (top_unique fun g _ => h g)
        obtain ⟨g, hg⟩ := hne
        let : Nontrivial U := ⟨⟨g, 1, fun h => hg (h.symm ▸ B.one_mem)⟩⟩
        obtain ⟨N, hN, hpN⟩ := exists_central_prime_layer hU
        let : N.Normal := ⟨fun x hx y => by
          have hc := (Subgroup.mem_center_iff.mp (hN hx)) y
          simpa [hc, mul_assoc] using hx⟩
        have hsmall : Nat.card (U ⧸ N) < s := by
          have he := N.card_mul_index
          change Nat.card N * Nat.card (U ⧸ N) = Nat.card U at he
          rw [hpN, hsize] at he
          have hc : 0 < Nat.card (U ⧸ N) := Nat.card_pos
          nlinarith [hp.one_lt]
        let Q := B.map (QuotientGroup.mk' N)
        have hrec (c : ℕ) (hQ : Q.index = p ^ c) (l : ℕ) :=
          ih (Nat.card (U ⧸ N)) hsmall rfl (hU.to_quotient N) Q c hQ l
        by_cases hNB : N ≤ B
        · have hQ : Q.index = p ^ (b + 1) :=
            (B.index_map_eq (QuotientGroup.mk'_surjective N) (by simpa using hNB)).trans hB
          exact (relative_rank_quotient_le B N hNB _).trans (hrec _ hQ _)
        · have hQ : Q.index = p ^ b := by
            have he := (prime_quotient_relIndex hp N hpN
              (show B ≤ ⊤ from le_top) hNB).1 (show N ≤ ⊤ from le_top)
            rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
              Subgroup.relIndex_top_right, Subgroup.relIndex_top_right, hB, pow_succ] at he
            exact Nat.eq_of_mul_eq_mul_right hp.pos he
          calc
            _ ≤ _ := central_successor_rank_upper B N hN hNB hp hpN j
            _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (hrec _ hQ (j + 1)))
              (hrec _ hQ j)
            _ ≤ _ := elementary_successor_rank_lower j (Fin b → ZMod p)
            _ ≤ _ := subspaces_le_of_equiv (splitCoordinates (ZMod p) b).symm _


/-- The order-by-order prime-power comparison for any finite ambient group. -/
theorem prime_power_rank {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) {a : ℕ} (hi : H.index = p ^ a) (k : ℕ) :
    Nat.card (RelativeRank H (p ^ k)) ≤
      Nat.card (Subspaces (ZMod p) (Fin a → ZMod p) (p ^ k)) := by
  let P : Sylow p G := Classical.choice inferInstance
  have hPH := sylow_transitive H hi P
  let f (K : RelativeRank H (p ^ k)) : RelativeRank (H.subgroupOf P) (p ^ k) :=
    ⟨K.val.subgroupOf P, Subgroup.subgroupOf_mono _ K.property.1,
      (restrict_relIndex K.property.1 hPH).trans K.property.2⟩
  have hf : Function.Injective f := by
    intro K L he
    have hm := congrArg (fun J : RelativeRank (H.subgroupOf P) (p ^ k) => J.val) he
    have hh := restrict_injective H P hPH
      (a₁ := ⟨K.val, K.property.1⟩) (a₂ := ⟨L.val, L.property.1⟩) (Subtype.ext hm)
    exact Subtype.ext (congrArg (fun J : {K : Subgroup G // H ≤ K} => J.val) hh)
  exact (Nat.card_le_card_of_injective f hf).trans
    (pgroup_rank_comparison P.isPGroup' (H.subgroupOf P) ((restrict_index H P hPH).trans hi) k)

open Classical in
/-- Every prime-power interval embeds in an elementary abelian group
with each relative index retained as the order of its image subgroup. -/
theorem prime_power_interval_rank_embedding {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] (B : Subgroup G) {a : ℕ} (hi : B.index = p ^ a) :
    ∃ e : {K : Subgroup G // B ≤ K} ↪ Subgroup (Multiplicative (Fin a → ZMod p)),
      ∀ K, Nat.card (e K) = B.relIndex K.val := by
  classical
  let V := Fin a → ZMod p
  let S (r : ℕ) := RelativeRank B r
  let T (r : ℕ) := Subspaces (ZMod p) V r
  have hc (r : ℕ) : Nat.card (S r) ≤ Nat.card (T r) := by
    by_cases h : Nonempty (S r)
    · let K := Classical.choice h
      have hd := Subgroup.relIndex_dvd_index_of_le K.property.1
      rw [K.property.2, hi] at hd
      obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
      exact prime_power_rank B hi k
    · let : IsEmpty (S r) := not_nonempty_iff.mp h
      simp
  have he (r : ℕ) : Nonempty (S r ↪ T r) := by
    let : Fintype (S r) := Fintype.ofFinite _
    let : Fintype (T r) := Fintype.ofFinite _
    apply Function.Embedding.nonempty_of_card_le
    simpa only [← Nat.card_eq_fintype_card] using hc r
  let f (r : ℕ) := Classical.choice (he r)
  let tag (K : {K : Subgroup G // B ≤ K}) : Sigma S :=
    ⟨B.relIndex K.val, ⟨K.val, K.property, rfl⟩⟩
  have htag : Function.Injective tag := by
    intro K L he
    exact Subtype.ext (congrArg (fun z : Sigma S => z.2.val) he)
  let send (z : Sigma S) : Sigma T := ⟨z.1, f z.1 z.2⟩
  have hsend : Function.Injective send := by
    rintro ⟨r, K⟩ ⟨s, L⟩ he
    have hrs : r = s := congrArg Sigma.fst he
    subst s
    exact congrArg (Sigma.mk r) ((f r).injective (Sigma.mk.inj_iff.mp he).2.eq)
  let eraseTag (z : Sigma T) : Submodule (ZMod p) V := z.2.val
  have herase : Function.Injective eraseTag := by
    rintro ⟨r, K⟩ ⟨s, L⟩ he
    have hKL : K.val = L.val := he
    have hrs : r = s := K.property.symm.trans
      ((congrArg (fun W : Submodule (ZMod p) V => Nat.card W) hKL).trans L.property)
    subst s
    exact congrArg (Sigma.mk r) (Subtype.ext hKL)
  let q := eraseTag ∘ send ∘ tag
  have hq (K : {K : Subgroup G // B ≤ K}) : Nat.card (q K) = B.relIndex K.val :=
    (f (B.relIndex K.val) ⟨K.val, K.property, rfl⟩).property
  have hqi : Function.Injective q := herase.comp (hsend.comp htag)
  let e : Submodule (ZMod p) V ≃ Subgroup (Multiplicative V) :=
    (AddSubgroup.toZModSubmodule p).symm.toEquiv.trans AddSubgroup.toSubgroup.toEquiv
  exact ⟨⟨e ∘ q, e.injective.comp hqi⟩, hq⟩

/-- The upstream subgroup comparison for every prime-power index. -/
theorem prime_power {p : ℕ} (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (H : Subgroup G) {a : ℕ} (hi : H.index = p ^ a) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, _⟩ := prime_power_interval_rank_embedding H hi
  refine ⟨Multiplicative (Fin a → ZMod p), inferInstance, ?_, Nat.card_le_card_of_injective e e.injective⟩
  change Nat.card (Fin a → ZMod p) = H.index
  rw [hi]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- Coprime indices exclude a common nontrivial Goursat quotient. -/
theorem coprime_product_overgroup {G T : Type*} [Group G] [Group T]
    (H : Subgroup G) (B : Subgroup T) (hc : H.index.Coprime B.index)
    {K : Subgroup (G × T)} (hK : H.prod B ≤ K) :
    ∃ (U : Subgroup G) (W : Subgroup T), H ≤ U ∧ B ≤ W ∧ K = U.prod W := by
  obtain ⟨U, W, M, N, _, _, e, he⟩ := K.goursat
  have hm : H ≤ M.map U.subtype := by
    intro x hx
    have hmem : (x, (1 : T)) ∈ K := hK ⟨hx, B.one_mem⟩
    rw [he] at hmem
    obtain ⟨⟨u, w⟩, huv, hw⟩ := hmem
    have hw1 : w = 1 := Subtype.ext (congrArg Prod.snd hw)
    have hgraph : e (QuotientGroup.mk' M u) = QuotientGroup.mk' N w := huv
    have hu : QuotientGroup.mk' M u = 1 := e.injective (by simpa [hw1] using hgraph)
    exact ⟨u, (QuotientGroup.eq_one_iff u).mp hu, congrArg Prod.fst hw⟩
  have hn : B ≤ N.map W.subtype := by
    intro y hy
    have hmem : ((1 : G), y) ∈ K := hK ⟨H.one_mem, hy⟩
    rw [he] at hmem
    obtain ⟨⟨u, w⟩, huv, hu⟩ := hmem
    have hu1 : u = 1 := Subtype.ext (congrArg Prod.fst hu)
    have hgraph : e (QuotientGroup.mk' M u) = QuotientGroup.mk' N w := huv
    have hw : QuotientGroup.mk' N w = 1 := by simpa [hu1] using hgraph.symm
    exact ⟨w, (QuotientGroup.eq_one_iff w).mp hw, congrArg Prod.snd hu⟩
  have hM : M.index ∣ H.index := by
    have hd := Subgroup.index_dvd_of_le hm
    rw [Subgroup.index_map_of_injective M U.subtype_injective, Subgroup.range_subtype] at hd
    exact (dvd_mul_right _ _).trans hd
  have hN : N.index ∣ B.index := by
    have hd := Subgroup.index_dvd_of_le hn
    rw [Subgroup.index_map_of_injective N W.subtype_injective, Subgroup.range_subtype] at hd
    exact (dvd_mul_right _ _).trans hd
  have hi : M.index = N.index := Nat.card_congr e.toEquiv
  have hMtop : M = ⊤ := Subgroup.index_eq_one.mp
    (Nat.eq_one_of_dvd_coprimes hc hM (hi.symm ▸ hN))
  have hNtop : N = ⊤ := Subgroup.index_eq_one.mp
    (hi.symm.trans (Subgroup.index_eq_one.mpr hMtop))
  have hU : H ≤ U := hm.trans ((Subgroup.map_le_range _ _).trans_eq (Subgroup.range_subtype U))
  have hW : B ≤ W := hn.trans ((Subgroup.map_le_range _ _).trans_eq (Subgroup.range_subtype W))
  refine ⟨U, W, hU, hW, ?_⟩
  rw [he]
  ext x
  constructor
  · rintro ⟨⟨u, w⟩, _, rfl⟩
    exact ⟨u.property, w.property⟩
  · intro hx
    let u : U := ⟨x.1, hx.1⟩
    let w : W := ⟨x.2, hx.2⟩
    have hu : QuotientGroup.mk' M u = 1 :=
      (QuotientGroup.eq_one_iff u).mpr (hMtop ▸ Subgroup.mem_top u)
    have hw : QuotientGroup.mk' N w = 1 :=
      (QuotientGroup.eq_one_iff w).mpr (hNtop ▸ Subgroup.mem_top w)
    exact ⟨(u, w), by change e (QuotientGroup.mk' M u) = QuotientGroup.mk' N w
                      rw [hu, hw, map_one], rfl⟩


private theorem subgroup_product_injective {G T : Type*} [Group G] [Group T] :
    Function.Injective (fun z : Subgroup G × Subgroup T => z.1.prod z.2) := by
  intro U W he
  apply Prod.ext
  · ext x
    have hx := SetLike.ext_iff.mp he (x, (1 : T))
    simpa [Subgroup.mem_prod] using hx
  · ext y
    have hy := SetLike.ext_iff.mp he ((1 : G), y)
    simpa [Subgroup.mem_prod] using hy

/-- An interval over a product with coprime indices is the product of the
two factor intervals as a finite type. -/
theorem coprime_product_interval_card {G T : Type*} [Group G] [Group T]
    (H : Subgroup G) (B : Subgroup T) (hc : H.index.Coprime B.index) :
    Nat.card {K : Subgroup (G × T) // H.prod B ≤ K} =
      Nat.card {U : Subgroup G // H ≤ U} * Nat.card {W : Subgroup T // B ≤ W} := by
  let f (z : {U : Subgroup G // H ≤ U} × {W : Subgroup T // B ≤ W}) :
      {K : Subgroup (G × T) // H.prod B ≤ K} :=
    ⟨z.1.val.prod z.2.val, fun _ hz => ⟨z.1.property hz.1, z.2.property hz.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro U W he
      have hh := subgroup_product_injective
        (a₁ := (U.1.val, U.2.val)) (a₂ := (W.1.val, W.2.val))
        (congrArg (fun K : {K : Subgroup (G × T) // H.prod B ≤ K} => K.val) he)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))
    · intro K
      obtain ⟨U, W, hU, hW, he⟩ := coprime_product_overgroup H B hc K.property
      exact ⟨(⟨U, hU⟩, ⟨W, hW⟩), Subtype.ext he.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod]

/-- Comparison groups combine over a direct product when the two bottom
indices are coprime. -/
theorem coprime_product_comparison {G T : Type} [Group G] [Group T] [Finite G] [Finite T]
    (H : Subgroup G) (B : Subgroup T) (hc : H.index.Coprime B.index)
    (hH : ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ))
    (hB : ∃ (Δ : Type) (_ : Group Δ), Nat.card Δ = B.index ∧
      Nat.card {K : Subgroup T // B ≤ K} ≤ Nat.card (Subgroup Δ)) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = (H.prod B).index ∧
      Nat.card {K : Subgroup (G × T) // H.prod B ≤ K} ≤ Nat.card (Subgroup Γ) := by
  obtain ⟨Γ, hΓ, hΓcard, hΓsub⟩ := hH
  obtain ⟨Δ, hΔ, hΔcard, hΔsub⟩ := hB
  have hΓnz : Nat.card Γ ≠ 0 := hΓcard.symm ▸ H.index_ne_zero_of_finite
  have hΔnz : Nat.card Δ ≠ 0 := hΔcard.symm ▸ B.index_ne_zero_of_finite
  let : Finite Γ := Nat.finite_of_card_ne_zero hΓnz
  let : Finite Δ := Nat.finite_of_card_ne_zero hΔnz
  refine ⟨Γ × Δ, inferInstance, ?_, ?_⟩
  · rw [Nat.card_prod, hΓcard, hΔcard, Subgroup.index_prod]
  · rw [coprime_product_interval_card H B hc]
    exact (Nat.mul_le_mul hΓsub hΔsub).trans (by
      rw [← Nat.card_prod]
      exact Nat.card_le_card_of_injective _ subgroup_product_injective)


/-- Transfer a comparison through an isomorphism of the ambient groups. -/
theorem lift_comparison_equiv {G T : Type} [Group G] [Group T] [Finite G] [Finite T]
    (e : G ≃* T) (H : Subgroup G)
    (comparison : ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = (H.map e.toMonoidHom).index ∧
      Nat.card {K : Subgroup T // H.map e.toMonoidHom ≤ K} ≤ Nat.card (Subgroup Γ)) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  obtain ⟨Γ, hΓ, hcard, hsub⟩ := comparison
  let f (K : {K : Subgroup G // H ≤ K}) :
      {L : Subgroup T // H.map e.toMonoidHom ≤ L} :=
    ⟨K.val.map e.toMonoidHom, Subgroup.map_mono K.property⟩
  have hf : Function.Injective f := by
    intro K L he
    exact Subtype.ext (Subgroup.map_injective e.injective
      (congrArg (fun J : {L : Subgroup T // H.map e.toMonoidHom ≤ L} => J.val) he))
  exact ⟨Γ, hΓ, hcard.trans (Subgroup.index_map_equiv H e),
    (Nat.card_le_card_of_injective f hf).trans hsub⟩

/-- A direct product of finite groups of coprime prime-power orders has a
comparison for every subgroup interval. -/
theorem two_prime_power_factors {G T : Type} [Group G] [Group T] [Finite G] [Finite T]
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hG : Nat.card G = p ^ a) (hT : Nat.card T = q ^ b)
    (hc : (Nat.card G).Coprime (Nat.card T)) (K : Subgroup (G × T)) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = K.index ∧
      Nat.card {L : Subgroup (G × T) // K ≤ L} ≤ Nat.card (Subgroup Γ) := by
  have hbot : (⊥ : Subgroup G).prod (⊥ : Subgroup T) ≤ K := by simp
  have hcop : (⊥ : Subgroup G).index.Coprime (⊥ : Subgroup T).index := by
    simpa only [Subgroup.index_bot] using hc
  obtain ⟨H, B, _, _, hK⟩ := coprime_product_overgroup ⊥ ⊥ hcop hbot
  have hh := H.index_dvd_card
  have hb := B.index_dvd_card
  have hcop' := hc.coprime_dvd_left hh |>.coprime_dvd_right hb
  rw [hG] at hh
  rw [hT] at hb
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hh
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp hb
  rw [hK]
  exact coprime_product_comparison H B hcop' (prime_power hp H hi) (prime_power hq B hj)


private def HasIntervalComparison (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
    Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ)

private theorem comparison_product {G T : Type} [Group G] [Group T] [Finite G] [Finite T]
    (hc : (Nat.card G).Coprime (Nat.card T)) (hG : HasIntervalComparison G)
    (hT : HasIntervalComparison T) : HasIntervalComparison (G × T) := by
  intro K
  have hbot : (⊥ : Subgroup G).prod (⊥ : Subgroup T) ≤ K := by simp
  have hcop : (⊥ : Subgroup G).index.Coprime (⊥ : Subgroup T).index := by
    simpa only [Subgroup.index_bot] using hc
  obtain ⟨H, B, _, _, hK⟩ := coprime_product_overgroup ⊥ ⊥ hcop hbot
  rw [hK]
  exact coprime_product_comparison H B
    ((hc.coprime_dvd_left H.index_dvd_card).coprime_dvd_right B.index_dvd_card) (hG H) (hT B)

private theorem comparison_fin_product (n : ℕ) : ∀ (T : Fin n → Type)
    [∀ i, Group (T i)] [∀ i, Finite (T i)],
    Pairwise (fun i j => (Nat.card (T i)).Coprime (Nat.card (T j))) →
    (∀ i, HasIntervalComparison (T i)) → HasIntervalComparison (∀ i, T i) := by
  induction n with
  | zero =>
    intro T _ _ _ _ H
    have htop : H = ⊤ := top_unique (fun g _ => by
      have hg : g = 1 := funext (fun i => Fin.elim0 i)
      exact hg.symm ▸ H.one_mem)
    exact prime_power (p := 2) Nat.prime_two H (a := 0)
      (by rw [htop, Subgroup.index_top, pow_zero])
  | succ n ih =>
    intro T _ _ hc hT H
    let U (i : Fin n) := T i.succ
    let e : (∀ i, T i) ≃* T 0 × (∀ i, U i) :=
      { (Fin.consEquiv T).symm with map_mul' := fun _ _ => rfl }
    have hU : Pairwise (fun i j => (Nat.card (U i)).Coprime (Nat.card (U j))) :=
      fun i j he => hc (fun hs => he (Fin.succ_injective _ hs))
    have hcop : (Nat.card (T 0)).Coprime (Nat.card (∀ i, U i)) := by
      rw [Nat.card_pi]
      exact Nat.coprime_prod_right_iff.mpr (fun i _ => hc (Fin.succ_ne_zero i).symm)
    exact lift_comparison_equiv e H
      (comparison_product hcop (hT 0) (ih U hU (fun i => hT i.succ)) (H.map e.toMonoidHom))

private def reindexGroups {ι κ : Type*} (S : ι → Type*) [∀ i, Group (S i)]
    (e : ι ≃ κ) : (∀ i, S i) ≃* (∀ j, S (e.symm j)) :=
  { Equiv.piCongrLeft' S e with map_mul' := fun _ _ => rfl }

/-- The subgroup comparison for all finite nilpotent ambient groups. -/
theorem nilpotent_comparison {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (H : Subgroup G) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  classical
  let ι := ↑(Nat.card G).primeFactors
  let P (p : ι) : Sylow p.val G := Classical.choice inferInstance
  let S (p : ι) : Type := (P p : Subgroup G)
  let e : (∀ p : ι, S p) ≃* G :=
    (MulEquiv.piCongrRight (fun p : ι => by
      let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      let : Unique (Sylow p.val G) := Sylow.unique_of_normal (P p) inferInstance
      exact (MulEquiv.piUnique (fun Q : Sylow p.val G => (Q : Subgroup G))).symm)).trans
      (Sylow.directProductOfNormal fun _ => inferInstance)
  let τ := Fintype.equivFin ι
  let T (i : Fin (Fintype.card ι)) : Type := S (τ.symm i)
  let e' := e.symm.trans (reindexGroups S τ)
  have hcop : Pairwise (fun i j => (Nat.card (T i)).Coprime (Nat.card (T j))) := by
    intro i j hij
    let : Fact (τ.symm i).val.Prime := ⟨Nat.prime_of_mem_primeFactors (τ.symm i).property⟩
    let : Fact (τ.symm j).val.Prime := ⟨Nat.prime_of_mem_primeFactors (τ.symm j).property⟩
    exact IsPGroup.coprime_card_of_ne _ _ (fun h => hij (τ.symm.injective (Subtype.ext h)))
      _ _ (P (τ.symm i)).isPGroup' (P (τ.symm j)).isPGroup'
  have hcomp (i : Fin (Fintype.card ι)) : HasIntervalComparison (T i) := by
    intro B
    let : Fact (τ.symm i).val.Prime := ⟨Nat.prime_of_mem_primeFactors (τ.symm i).property⟩
    have hPG : IsPGroup (τ.symm i).val (T i) := (P (τ.symm i)).isPGroup'
    obtain ⟨n, hn⟩ := hPG.exists_card_eq
    have hd := B.index_dvd_card
    rw [hn] at hd
    have hp : (τ.symm i).val.Prime := Fact.out
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact prime_power hp B hk
  exact lift_comparison_equiv e' H
    (comparison_fin_product _ T hcop hcomp (H.map e'.toMonoidHom))

/-- A nilpotent subgroup transitive on the bottom cosets gives a comparison. -/
theorem nilpotent_transitive_comparison {G : Type} [Group G] [Finite G]
    (H P : Subgroup G) [Group.IsNilpotent P]
    (hPH : ∀ g : G, ∃ p ∈ P, ∃ h ∈ H, p * h = g) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) :=
  lift_comparison H P hPH (nilpotent_comparison (H.subgroupOf P))


/-- Coprimality forces a homomorphism trivial on the bottom to be trivial. -/
theorem relative_hom_eq_one_of_coprime {G A : Type*} [Group G] [Group A]
    (B : Subgroup G) (h : B.index.Coprime (Nat.card A))
    (f : G →* A) (hf : ∀ g ∈ B, f g = 1) : f = 1 := by
  have hb : B ≤ f.ker := fun g hg => hf g hg
  have hd := Subgroup.index_dvd_of_le hb
  have hr : f.ker.index ∣ Nat.card A := by
    rw [Subgroup.index_ker]
    exact Subgroup.card_dvd_of_le (show f.range ≤ ⊤ from le_top) |>.trans
      (Subgroup.card_top (G := A)).dvd
  exact MonoidHom.ker_eq_top_iff.mp
    (Subgroup.index_eq_one.mp (Nat.eq_one_of_dvd_coprimes h hd hr))

/-- A coprime central quotient fiber has at most one lift that avoids the kernel. -/
theorem central_quotient_fiber_coprime {G : Type u} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G)
    (J : Subgroup (G ⧸ N))
    (hc : ((H.map (QuotientGroup.mk' N)).relIndex J).Coprime (Nat.card N)) :
    Nat.card {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N} ≤ 1 := by
  apply central_quotient_fiber_bound_of H N hN J
  intro U A _ _ _ _ B hB hA
  have hc' : B.index.Coprime (Nat.card A) := by simpa [hB, hA] using hc
  let f : {f : U →* A // ∀ g ∈ B, f g = 1} → Unit := fun _ => ()
  have hf : Function.Injective f := by
    intro x y _
    exact Subtype.ext ((relative_hom_eq_one_of_coprime B hc' x.val x.property).trans
      (relative_hom_eq_one_of_coprime B hc' y.val y.property).symm)
  simpa using Nat.card_le_card_of_injective f hf


/-- Lift the comparison across a central prime layer coprime to the quotient index. -/
theorem lift_coprime_central_prime {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hpN : Nat.card N = p) (havoid : ¬ N ≤ H)
    (hc : (H.map (QuotientGroup.mk' N)).index.Coprime p)
    (comparison : ∃ (Γ : Type) (_ : Group Γ),
      Nat.card Γ = (H.map (QuotientGroup.mk' N)).index ∧
        Nat.card {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ≤
          Nat.card (Subgroup Γ)) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  classical
  obtain ⟨Γ, hΓ, hΓcard, hΓsub⟩ := comparison
  let Q := H.map (QuotientGroup.mk' N)
  have he : Q.index * p = H.index := by
    have h := (prime_quotient_relIndex hp N hpN
      (show H ≤ ⊤ from le_top) havoid).1 (show N ≤ ⊤ from le_top)
    rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
      Subgroup.relIndex_top_right, Subgroup.relIndex_top_right] at h
    exact h
  let : Finite Γ := Nat.finite_of_card_ne_zero (hΓcard.symm ▸ Q.index_ne_zero_of_finite)
  let f (K : {K : Subgroup G // H ≤ K}) : {J : Subgroup (G ⧸ N) // Q ≤ J} :=
    ⟨K.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.property⟩
  have hf (J : {J : Subgroup (G ⧸ N) // Q ≤ J}) :
      Nat.card {K // f K = J} ≤ 2 := by
    let T := {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val}
    let g (K : {K // f K = J}) : T :=
      ⟨K.val.val, K.val.property, congrArg (fun J : {J : Subgroup (G ⧸ N) // Q ≤ J} => J.val)
        K.property⟩
    have hg : Function.Injective g := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : T => x.val) h))
    have hcJ : (Q.relIndex J.val).Coprime (Nat.card N) := by
      rw [hpN]
      exact hc.coprime_dvd_left (Subgroup.relIndex_dvd_index_of_le J.property)
    exact (Nat.card_le_card_of_injective g hg).trans
      (central_prime_quotient_fiber_bound_of H N J.val hp hpN 1
        (central_quotient_fiber_coprime H N hN J.val hcJ))
  have hcount := finite_fiber_card_bound f 2 hf
  let P (x : Subgroup Γ × Bool) : Subgroup (Γ × N) :=
    x.1.prod (if x.2 then ⊤ else ⊥)
  have hbot : (⊥ : Subgroup N) ≠ ⊤ := by
    intro h
    have he := congrArg (fun L : Subgroup N => Nat.card L) h
    rw [Subgroup.card_bot, Subgroup.card_top, hpN] at he
    exact hp.ne_one he.symm
  have hP : Function.Injective P := by
    rintro ⟨S, b⟩ ⟨T, c⟩ heq
    have hpairs := subgroup_product_injective (a₁ := (S, if b then (⊤ : Subgroup N) else ⊥))
      (a₂ := (T, if c then (⊤ : Subgroup N) else ⊥)) heq
    have hST : S = T := congrArg Prod.fst hpairs
    apply Prod.ext hST
    have h := congrArg Prod.snd hpairs
    cases b <;> cases c <;> simp_all
  refine ⟨Γ × N, inferInstance, ?_, ?_⟩
  · rw [Nat.card_prod, hΓcard, hpN]
    exact he
  · have hg := Nat.card_le_card_of_injective P hP
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hg
    exact hcount.trans ((Nat.mul_le_mul_right _ hΓsub).trans hg)


/-- For a normal layer of prime index over its bottom intersection, every
overgroup either contains the layer or normalizes the bottom intersection. -/
theorem prime_layer_overgroup_dichotomy {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] {p : ℕ} (hp : p.Prime)
    (hi : H.relIndex N = p) :
    ∀ K : Subgroup G, H ≤ K → N ≤ K ∨ K ≤ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G) := by
  intro K hHK
  have hd := Subgroup.relIndex_dvd_of_le_left (L := N) hHK
  rw [hi] at hd
  rcases (Nat.dvd_prime hp).mp hd with h1 | h2
  · exact Or.inl (Subgroup.relIndex_eq_one.mp h1)
  · have hm := Subgroup.relIndex_inf_mul_relIndex H K N
    rw [inf_of_le_left hHK, h2, hi] at hm
    have hr : H.relIndex (K ⊓ N) = 1 := by
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      simpa using hm
    have he : K ⊓ N = H ⊓ N :=
      le_antisymm (le_inf (Subgroup.relIndex_eq_one.mp hr) inf_le_right)
        (inf_le_inf_right N hHK)
    apply Or.inr
    rw [← he, Subgroup.le_normalizer_iff]
    intro k hk g hg
    exact ⟨K.mul_mem (K.mul_mem hk hg.1) (K.inv_mem hk),
      (inferInstance : N.Normal).conj_mem g hg.2 k⟩

private noncomputable abbrev IntervalCount {G : Type*} [Group G] (H : Subgroup G) :=
  Nat.card {K : Subgroup G // H ≤ K}

private def ComparisonAt {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧ IntervalCount H ≤ Nat.card (Subgroup Γ)

private theorem comparison_padding {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (m : ℕ) (hm : 1 < m) (h : ComparisonAt H) :
    ∃ (Γ : Type) (_ : Group Γ),
      Nat.card Γ = H.index * m ∧ IntervalCount H * 2 ≤ Nat.card (Subgroup Γ) := by
  classical
  obtain ⟨Γ, hΓ, hcard, hsub⟩ := h
  let : Finite Γ := Nat.finite_of_card_ne_zero (hcard.symm ▸ H.index_ne_zero_of_finite)
  let : NeZero m := ⟨by omega⟩
  let A := Multiplicative (ZMod m)
  have hA : Nat.card A = m := by
    change Nat.card (ZMod m) = m
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hbot : (⊥ : Subgroup A) ≠ ⊤ := by
    intro he
    have hc := congrArg (fun S : Subgroup A => Nat.card S) he
    rw [Subgroup.card_bot, Subgroup.card_top, hA] at hc
    omega
  let f (z : Subgroup Γ × Bool) : Subgroup (Γ × A) :=
    z.1.prod (if z.2 then ⊤ else ⊥)
  have hf : Function.Injective f := by
    rintro ⟨S, b⟩ ⟨T, c⟩ he
    have hpair := subgroup_product_injective (a₁ := (S, if b then (⊤ : Subgroup A) else ⊥))
      (a₂ := (T, if c then (⊤ : Subgroup A) else ⊥)) he
    have hs : S = T := congrArg Prod.fst hpair
    apply Prod.ext hs
    have hb := congrArg Prod.snd hpair
    cases b <;> cases c <;> simp_all
  refine ⟨Γ × A, inferInstance, ?_, ?_⟩
  · rw [Nat.card_prod, hcard, hA]
  · have hb := Nat.card_le_card_of_injective f hf
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hb
    exact (Nat.mul_le_mul_right _ hsub).trans hb

open Classical in
/-- The two branches preserve relative rank, with the layer prime restored
on the quotient branch. -/
theorem prime_layer_branch_embedding {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] {p : ℕ} (hp : p.Prime) (hi : H.relIndex N = p) :
    let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
    let Q := H.map (QuotientGroup.mk' N)
    ∃ f : {K : Subgroup G // H ≤ K} →
        {J : Subgroup (G ⧸ N) // Q ≤ J} ⊕ {L : Subgroup T // H.subgroupOf T ≤ L},
      Function.Injective f ∧ (∀ K, (∃ J, f K = Sum.inl J) ↔ N ≤ K.val) ∧ ∀ K,
        Sum.elim (fun J : {J : Subgroup (G ⧸ N) // Q ≤ J} => p * Q.relIndex J.val)
          (fun L : {L : Subgroup T // H.subgroupOf T ≤ L} => (H.subgroupOf T).relIndex L.val)
          (f K) = H.relIndex K.val := by
  classical
  let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
  let Q := H.map (QuotientGroup.mk' N)
  let f (K : {K : Subgroup G // H ≤ K}) :
      {J : Subgroup (G ⧸ N) // Q ≤ J} ⊕ {L : Subgroup T // H.subgroupOf T ≤ L} :=
    if N ≤ K.val then Sum.inl ⟨K.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.property⟩
    else Sum.inr ⟨K.val.subgroupOf T, Subgroup.subgroupOf_mono T K.property⟩
  have hf : Function.Injective f := by
    intro K L he
    by_cases hK : N ≤ K.val <;> by_cases hL : N ≤ L.val
    · simp [f, hK, hL] at he
      have hh := congrArg (Subgroup.comap (QuotientGroup.mk' N)) he
      apply Subtype.ext
      simpa [sup_eq_right.mpr hK, sup_eq_right.mpr hL] using hh
    · simp [f, hK, hL] at he
    · simp [f, hK, hL] at he
    · simp [f, hK, hL] at he
      have hkT := (prime_layer_overgroup_dichotomy H N hp hi K.val K.property).resolve_left hK
      have hlT := (prime_layer_overgroup_dichotomy H N hp hi L.val L.property).resolve_left hL
      apply Subtype.ext
      have hk : K.val ≤ T := hkT
      have hl : L.val ≤ T := hlT
      exact (inf_of_le_left hk).symm.trans (he.trans (inf_of_le_left hl))
  refine ⟨f, hf, ?_, ?_⟩
  · intro K
    by_cases h : N ≤ K.val
    · exact ⟨fun _ => h, fun _ => ⟨⟨K.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.property⟩, by simp [f, h]⟩⟩
    · simp [f, h]
  intro K
  by_cases hK : N ≤ K.val
  · simp only [f, if_pos hK, Sum.elim_inl]
    have h := quotient_relIndex_mul N K.property
    rw [hi, Subgroup.relIndex_eq_one.mpr hK, mul_one, mul_comm] at h
    exact h
  · simp only [f, if_neg hK, Sum.elim_inr]
    have hkT : K.val ≤ T :=
      (prime_layer_overgroup_dichotomy H N hp hi K.val K.property).resolve_left hK
    exact Subgroup.relIndex_subgroupOf hkT

open Classical in
/-- The two branches preserve relative rank, with the layer prime restored
on the quotient branch. -/
theorem prime_layer_interval_embedding {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] {p : ℕ} (hp : p.Prime) (hi : H.relIndex N = p) :
    let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
    let Q := H.map (QuotientGroup.mk' N)
    ∃ f : {K : Subgroup G // H ≤ K} →
        {J : Subgroup (G ⧸ N) // Q ≤ J} ⊕ {L : Subgroup T // H.subgroupOf T ≤ L},
      Function.Injective f ∧ ∀ K,
        Sum.elim (fun J : {J : Subgroup (G ⧸ N) // Q ≤ J} => p * Q.relIndex J.val)
          (fun L : {L : Subgroup T // H.subgroupOf T ≤ L} => (H.subgroupOf T).relIndex L.val)
          (f K) = H.relIndex K.val := by
  obtain ⟨f, hf, _, hr⟩ := prime_layer_branch_embedding H N hp hi
  exact ⟨f, hf, hr⟩

open Classical in
/-- The normalizer branch only needs a weight that bounds the ranks of
overgroups avoiding the layer. -/
theorem prime_layer_weighted_interval_le_of_avoided {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] {p : ℕ} (hp : p.Prime) (hi : H.relIndex N = p)
    [Fintype {K : Subgroup G // H ≤ K}]
    [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}]
    [Fintype {L : Subgroup (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) //
      H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) ≤ L}]
    (w u : ℕ → ℕ)
    (hu : ∀ K : Subgroup G, H ≤ K → ¬ N ≤ K → w (H.relIndex K) ≤ u (H.relIndex K)) :
    let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
    let Q := H.map (QuotientGroup.mk' N)
    (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
      (∑ J : {J : Subgroup (G ⧸ N) // Q ≤ J}, w (p * Q.relIndex J.val)) +
        ∑ L : {L : Subgroup T // H.subgroupOf T ≤ L}, u ((H.subgroupOf T).relIndex L.val) := by
  classical
  let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
  let Q := H.map (QuotientGroup.mk' N)
  let g : {J : Subgroup (G ⧸ N) // Q ≤ J} ⊕ {L : Subgroup T // H.subgroupOf T ≤ L} → ℕ :=
    Sum.elim (fun J => w (p * Q.relIndex J.val)) (fun L => u ((H.subgroupOf T).relIndex L.val))
  obtain ⟨f, hf, hb, hr⟩ := prime_layer_branch_embedding H N hp hi
  change _ ≤ (∑ J, g (Sum.inl J)) + ∑ L, g (Sum.inr L)
  rw [← Fintype.sum_sum_type]
  calc
    (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤ ∑ K, g (f K) := by
      apply Finset.sum_le_sum
      intro K _
      have h := hr K
      cases he : f K with
      | inl J =>
        rw [he] at h
        exact (congrArg w h.symm).le
      | inr L =>
        rw [he] at h
        have hK : ¬ N ≤ K.val := by
          intro hN
          obtain ⟨J, hJ⟩ := (hb K).mpr hN
          rw [he] at hJ
          contradiction
        exact (hu K.val K.property hK).trans_eq (congrArg u h.symm)
    _ = ∑ S ∈ Finset.univ.image f, g S := (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ S, g S := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

open Classical in
/-- Bound an arbitrary nonnegative weighted interval by the quotient
and normalizer sums, restoring the layer prime in the quotient ranks. -/
theorem prime_layer_weighted_interval_le {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] {p : ℕ} (hp : p.Prime) (hi : H.relIndex N = p)
    [Fintype {K : Subgroup G // H ≤ K}]
    [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}]
    [Fintype {L : Subgroup (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) //
      H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) ≤ L}]
    (w : ℕ → ℕ) :
    let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
    let Q := H.map (QuotientGroup.mk' N)
    (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
      (∑ J : {J : Subgroup (G ⧸ N) // Q ≤ J}, w (p * Q.relIndex J.val)) +
        ∑ L : {L : Subgroup T // H.subgroupOf T ≤ L}, w ((H.subgroupOf T).relIndex L.val) :=
  prime_layer_weighted_interval_le_of_avoided H N hp hi w w (fun _ _ _ => le_rfl)

open Classical in
/-- If the layer order is absent from the quotient index, avoided
overgroups have ranks prime to the layer order. -/
theorem prime_layer_avoided_rank_not_dvd {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] {q : ℕ} (hq : q.Prime) (hi : H.relIndex N = q)
    (hc : ¬ q ∣ (H.map (QuotientGroup.mk' N)).index)
    (K : Subgroup G) (hHK : H ≤ K) (hNK : ¬ N ≤ K) :
    ¬ q ∣ H.relIndex K := by
  have hd := Subgroup.relIndex_dvd_of_le_left (L := N) hHK
  rw [hi] at hd
  have hk : K.relIndex N = q :=
    ((Nat.dvd_prime hq).mp hd).resolve_left (fun h => hNK (Subgroup.relIndex_eq_one.mp h))
  have he := quotient_relIndex_mul N hHK
  rw [hi, hk] at he
  have hr := Nat.eq_of_mul_eq_mul_right hq.pos he
  intro h
  exact hc ((hr.symm ▸ h).trans (Subgroup.relIndex_dvd_index_of_le (Subgroup.map_mono hHK)))

open Classical in
/-- At a prime relative layer coprime to its quotient index, only ranks
free of the layer prime are needed in the normalizer branch. -/
theorem prime_layer_weighted_interval_le_separated {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] {q : ℕ} (hq : q.Prime) (hi : H.relIndex N = q)
    (hc : ¬ q ∣ (H.map (QuotientGroup.mk' N)).index)
    [Fintype {K : Subgroup G // H ≤ K}]
    [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}]
    [Fintype {L : Subgroup (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) //
      H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) ≤ L}]
    (w : ℕ → ℕ) :
    let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
    let Q := H.map (QuotientGroup.mk' N)
    (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
      (∑ J : {J : Subgroup (G ⧸ N) // Q ≤ J}, w (q * Q.relIndex J.val)) +
        ∑ L : {L : Subgroup T // H.subgroupOf T ≤ L},
          if q ∣ (H.subgroupOf T).relIndex L.val then 0 else w ((H.subgroupOf T).relIndex L.val) := by
  classical
  refine prime_layer_weighted_interval_le_of_avoided H N hq hi w (fun r => if q ∣ r then 0 else w r) ?_
  intro K hHK hNK
  rw [if_neg (prime_layer_avoided_rank_not_dvd H N hq hi hc K hHK hNK)]

open Classical in
/-- Padding a comparison by a nontrivial group doubles its weighted sum
whenever the weight cannot decrease on adjoining the padding order. -/
theorem weighted_product_padding {Q A : Type*} [Group Q] [Group A]
    [Fintype (Subgroup Q)] [Fintype (Subgroup (Q × A))]
    (hA : 1 < Nat.card A) (w : ℕ → ℕ)
    (hw : ∀ r : ℕ, w r ≤ w (r * Nat.card A)) :
    (∑ J : Subgroup Q, w (Nat.card J)) * 2 ≤
      ∑ K : Subgroup (Q × A), w (Nat.card K) := by
  classical
  have hb : (⊥ : Subgroup A) ≠ ⊤ := by
    intro he
    have hc := congrArg (fun S : Subgroup A => Nat.card S) he
    rw [Subgroup.card_bot, Subgroup.card_top] at hc
    omega
  let f (z : Subgroup Q × Bool) : Subgroup (Q × A) :=
    z.1.prod (if z.2 then ⊤ else ⊥)
  have hf : Function.Injective f := by
    rintro ⟨S, b⟩ ⟨T, c⟩ he
    have hpair := subgroup_product_injective (a₁ := (S, if b then (⊤ : Subgroup A) else ⊥))
      (a₂ := (T, if c then (⊤ : Subgroup A) else ⊥)) he
    have hs : S = T := congrArg Prod.fst hpair
    apply Prod.ext hs
    have hbc := congrArg Prod.snd hpair
    cases b <;> cases c <;> simp_all
  let g (K : Subgroup (Q × A)) := w (Nat.card K)
  calc
    (∑ J : Subgroup Q, w (Nat.card J)) * 2 = ∑ z : Subgroup Q × Bool, w (Nat.card z.1) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← Finset.sum_add_distrib, Nat.mul_two]
    _ ≤ ∑ z, g (f z) := by
      apply Finset.sum_le_sum
      rintro ⟨J, b⟩ _
      change w (Nat.card J) ≤ w (Nat.card (J.prod (if b then ⊤ else ⊥ : Subgroup A)))
      rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]
      cases b
      · simp
      · simpa only [Bool.true_eq, if_true, Subgroup.card_top] using hw (Nat.card J)
    _ = ∑ K ∈ Finset.univ.image f, g K := (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ K, g K := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem prime_layer_branch_indices {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] {p : ℕ} (hi : H.relIndex N = p) (hnon : ¬ (H ⊓ N).Normal) :
    let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
    T ≠ ⊤ ∧ (H.subgroupOf T).index * T.index = H.index ∧
      (H.map (QuotientGroup.mk' N)).index * p = H.index := by
  let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
  let Q := H.map (QuotientGroup.mk' N)
  have hT : T ≠ ⊤ := fun he => hnon (Subgroup.normalizer_eq_top_iff.mp he)
  have hHT : H ≤ T := by
    apply Subgroup.le_normalizer_iff.mpr
    intro h hh k hk
    exact ⟨H.mul_mem (H.mul_mem hh hk.1) (H.inv_mem hh),
      (inferInstance : N.Normal).conj_mem k hk.2 h⟩
  have hTmul : (H.subgroupOf T).index * T.index = H.index := Subgroup.relIndex_mul_index hHT
  have hQmul : Q.index * p = H.index := by
    rw [← hi, ← relIndex_sup_normal H N]
    have hmap : Q.index = (H ⊔ N).index := by
      rw [Subgroup.index_map, QuotientGroup.ker_mk',
        MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N), Subgroup.index_top, mul_one]
    rw [hmap, mul_comm]
    exact Subgroup.relIndex_mul_index le_sup_left
  exact ⟨hT, hTmul, hQmul⟩

/-- The nonnormal-intersection branch lifts a comparison from one of two
smaller intervals. This step only needs the prime relative index in the layer. -/
theorem lift_prime_layer_nonnormal_intersection {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] {p : ℕ} (hp : p.Prime) (hi : H.relIndex N = p)
    (hnon : ¬ (H ⊓ N).Normal)
    (upper : ComparisonAt (H.map (QuotientGroup.mk' N)))
    (lower : ComparisonAt (H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)))) :
    ComparisonAt H := by
  classical
  let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
  let Q := H.map (QuotientGroup.mk' N)
  have ⟨hT, hTmul, hQmul⟩ := prime_layer_branch_indices H N hi hnon
  obtain ⟨f, hf, _⟩ := prime_layer_interval_embedding H N hp hi
  have hcount : IntervalCount H ≤ IntervalCount Q + IntervalCount (H.subgroupOf T) := by
    have hh := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_sum] at hh
  by_cases hu : IntervalCount (H.subgroupOf T) ≤ IntervalCount Q
  · obtain ⟨Γ, hΓ, hsize, hb⟩ := comparison_padding Q p hp.one_lt upper
    exact ⟨Γ, hΓ, hsize.trans hQmul, le_trans (by omega) hb⟩
  · obtain ⟨Γ, hΓ, hsize, hb⟩ := comparison_padding (H.subgroupOf T) T.index
      (T.one_lt_index_of_ne_top hT) lower
    exact ⟨Γ, hΓ, hsize.trans hTmul, le_trans (by omega) hb⟩


open Classical in
/-- The nonnormal-intersection branch for a divisibility-monotone weight
that ignores the layer prime. The comparison can use either smaller interval. -/
theorem lift_weighted_prime_layer_nonnormal_intersection {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] {p : ℕ} (hp : p.Prime) (hi : H.relIndex N = p)
    (hnon : ¬ (H ⊓ N).Normal)
    [Fintype {K : Subgroup G // H ≤ K}]
    [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}]
    [Fintype {L : Subgroup (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) //
      H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) ≤ L}]
    (w : ℕ → ℕ) (hw : ∀ ⦃m n⦄, m ∣ n → w m ≤ w n) (hpw : ∀ m, w (p * m) = w m)
    (P : ∀ (Γ : Type) [Group Γ], Prop)
    (upper : ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype (Subgroup Γ)),
      Nat.card Γ = (H.map (QuotientGroup.mk' N)).index ∧
        P (Γ × Multiplicative (ZMod p)) ∧
        (∑ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
          w ((H.map (QuotientGroup.mk' N)).relIndex J.val)) ≤
          ∑ J : Subgroup Γ, w (Nat.card J))
    (lower :
      let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
      ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype (Subgroup Γ)),
        Nat.card Γ = (H.subgroupOf T).index ∧
          P (Γ × Multiplicative (ZMod T.index)) ∧
          (∑ L : {L : Subgroup T // H.subgroupOf T ≤ L}, w ((H.subgroupOf T).relIndex L.val)) ≤
            ∑ J : Subgroup Γ, w (Nat.card J)) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype (Subgroup Γ)),
      Nat.card Γ = H.index ∧ P Γ ∧
        (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
          ∑ J : Subgroup Γ, w (Nat.card J) := by
  classical
  let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
  let Q := H.map (QuotientGroup.mk' N)
  have ⟨hT, hTmul, hQmul⟩ := prime_layer_branch_indices H N hi hnon
  have hb := prime_layer_weighted_interval_le H N hp hi w
  simp only [hpw] at hb
  let upperSum := ∑ J : {J : Subgroup (G ⧸ N) // Q ≤ J}, w (Q.relIndex J.val)
  let lowerSum := ∑ L : {L : Subgroup T // H.subgroupOf T ≤ L}, w ((H.subgroupOf T).relIndex L.val)
  have hpad {Γ : Type} [Group Γ] [Fintype (Subgroup Γ)] [Finite Γ]
      {m : ℕ} (hm : 1 < m) (hsize : Nat.card Γ * m = H.index)
      (hgood : P (Γ × Multiplicative (ZMod m)))
      (hcount : (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
        (∑ J : Subgroup Γ, w (Nat.card J)) * 2) :
      ∃ (Γ' : Type) (_ : Group Γ') (_ : Fintype (Subgroup Γ')),
        Nat.card Γ' = H.index ∧ P Γ' ∧
          (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
            ∑ J : Subgroup Γ', w (Nat.card J) := by
    let : NeZero m := ⟨by omega⟩
    let A := Multiplicative (ZMod m)
    have hcard : Nat.card A = m :=
      (Nat.card_eq_fintype_card (α := ZMod m)).trans (ZMod.card m)
    let : Fintype (Subgroup (Γ × A)) := Fintype.ofFinite _
    refine ⟨Γ × A, inferInstance, inferInstance, ?_, hgood, hcount.trans ?_⟩
    · rw [Nat.card_prod, hcard, hsize]
    · exact weighted_product_padding (hcard.symm ▸ hm) w (fun r => hw (dvd_mul_right r _))
  by_cases hu : lowerSum ≤ upperSum
  · obtain ⟨Γ, _, _, hsize, hgood, hcount⟩ := upper
    let : Finite Γ := Nat.finite_of_card_ne_zero (hsize.symm ▸ Q.index_ne_zero_of_finite)
    apply hpad hp.one_lt (hsize.symm ▸ hQmul) hgood
    exact hb.trans ((Nat.add_le_add (show upperSum ≤ _ from hcount) (hu.trans hcount)).trans_eq
      (Nat.mul_two _).symm)
  · obtain ⟨Γ, _, _, hsize, hgood, hcount⟩ := lower
    let : Finite Γ := Nat.finite_of_card_ne_zero
      (hsize.symm ▸ (H.subgroupOf T).index_ne_zero_of_finite)
    apply hpad (T.one_lt_index_of_ne_top hT) (hsize.symm ▸ hTmul) hgood
    exact hb.trans ((Nat.add_le_add ((le_of_not_ge hu).trans hcount) (show lowerSum ≤ _ from hcount)).trans_eq
      (Nat.mul_two _).symm)

/-- In a squarefree-index interval, an avoided normal \(p\)-group layer
has prime index over the bottom intersection. -/
theorem squarefree_layer_relIndex {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] {p a : ℕ} (hp : p.Prime)
    (hN : Nat.card N = p ^ a) (hs : Squarefree H.index) (havoid : ¬ N ≤ H) :
    H.relIndex N = p := by
  have hd := Subgroup.relIndex_dvd_card H N
  rw [hN] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hdiv : H.relIndex N ∣ H.index := by
    rw [← relIndex_sup_normal H N]
    exact Subgroup.relIndex_dvd_index_of_le le_sup_left
  have hsq := Squarefree.squarefree_of_dvd hdiv hs
  have hk0 : k ≠ 0 := by
    intro he
    exact havoid (Subgroup.relIndex_eq_one.mp (by simpa [he] using hk))
  rw [hk, Nat.squarefree_pow_iff hp.ne_one hk0] at hsq
  simpa [hsq.2] using hk

end LeftToSolve.MO242299
