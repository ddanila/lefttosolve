import SharedCentralLayerComparison

namespace LeftToSolve.MO242299

open scoped commutatorElement

/-- A noncentral minimal normal subgroup is killed by every homomorphism
to an abelian group. A nonidentity commutator lies in the kernel intersection. -/
theorem minimal_normal_subgroup_le_ker_of_noncentral {G A : Type*}
    [Group G] [Finite G] [CommGroup A] (N : Subgroup G) [N.Normal]
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hN : ¬ N ≤ Subgroup.center G) (f : G →* A) : N ≤ f.ker := by
  classical
  have hn : ∃ x ∈ N, x ∉ Subgroup.center G := by
    by_contra! h
    exact hN h
  obtain ⟨x, hx, hxc⟩ := hn
  have hg : ∃ g : G, g * x ≠ x * g := by
    by_contra! h
    exact hxc (Subgroup.mem_center_iff.mpr h)
  obtain ⟨g, hg⟩ := hg
  let z := ⁅g, x⁆
  have hz : z ∈ N := by
    change g * x * g⁻¹ * x⁻¹ ∈ N
    exact N.mul_mem ((inferInstance : N.Normal).conj_mem x hx g) (N.inv_mem hx)
  have hzne : z ≠ 1 := fun h => hg (commutatorElement_eq_one_iff_mul_comm.mp h)
  have hzker : z ∈ f.ker := by
    change f ⁅g, x⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have hEq : N ⊓ f.ker = N := by
    apply (hmin (N ⊓ f.ker) inferInstance inf_le_left).resolve_left
    intro he
    exact hzne (Subgroup.mem_bot.mp (he ▸ (show z ∈ N ⊓ f.ker from ⟨hz, hzker⟩)))
  exact hEq ▸ inf_le_right

/-- A noncentral minimal normal subgroup makes no contribution to relative
homomorphisms into a finite abelian group. -/
theorem relative_hom_card_eq_quotient_of_minimal_noncentral {G A : Type*}
    [Group G] [Finite G] [CommGroup A] [Finite A] (H N : Subgroup G) [N.Normal]
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (hN : ¬ N ≤ Subgroup.center G) :
    Nat.card {f : G →* A // ∀ g ∈ H, f g = 1} =
      Nat.card {f : G ⧸ N →* A // ∀ g ∈ H.map (QuotientGroup.mk' N), f g = 1} := by
  exact relative_hom_card_eq_of_maps_kill_kernel H _ (QuotientGroup.mk'_surjective N)
    (fun f _ => (QuotientGroup.ker_mk' N).symm ▸ minimal_normal_subgroup_le_ker_of_noncentral N hmin hN f)

/-- The noncentral order-prime layer is a minimal normal layer. -/
theorem relative_hom_card_eq_quotient_of_noncentral_prime {G A : Type*}
    [Group G] [Finite G] [CommGroup A] [Finite A] (H N : Subgroup G) [N.Normal]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) (hN : ¬ N ≤ Subgroup.center G) :
    Nat.card {f : G →* A // ∀ g ∈ H, f g = 1} =
      Nat.card {f : G ⧸ N →* A // ∀ g ∈ H.map (QuotientGroup.mk' N), f g = 1} := by
  apply relative_hom_card_eq_quotient_of_minimal_noncentral H N _ hN
  intro M _ hMN
  have hd := Subgroup.card_dvd_of_le hMN
  rw [hcard] at hd
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact Or.inl (Subgroup.card_eq_one.mp h)
  · exact Or.inr (Subgroup.eq_of_le_of_card_ge hMN (hcard.trans h.symm).le)

open Classical in
/-- A normal prime layer contributes a homomorphism factor only when
the projected action on it is trivial. -/
theorem relative_hom_card_le_quotient_mul_central_prime_factor {G A : Type*}
    [Group G] [Finite G] [CommGroup A] [Finite A] (H N : Subgroup G) [N.Normal]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) :
    Nat.card {f : G →* A // ∀ g ∈ H, f g = 1} ≤
      Nat.card {f : G ⧸ N →* A // ∀ g ∈ H.map (QuotientGroup.mk' N), f g = 1} *
        (if N ≤ Subgroup.center G then Nat.card (N →* A) else 1) := by
  by_cases hN : N ≤ Subgroup.center G
  · have hh := relative_hom_card_le_quotient_mul_kernel (A := A) H _ (QuotientGroup.mk'_surjective N)
    rw [QuotientGroup.ker_mk', mul_comm] at hh
    simpa only [if_pos hN] using hh
  · rw [if_neg hN, mul_one]
    exact (relative_hom_card_eq_quotient_of_noncentral_prime H N hp hcard hN).le

/-- The order of a subgroup over the quotient is its projected order
times the order of its intersection with the kernel. -/
theorem card_eq_card_projected_mul_kernel_intersection {G : Type*}
    [Group G] [Finite G] (N K : Subgroup G) [N.Normal] :
    Nat.card K = Nat.card (K.map (QuotientGroup.mk' N)) * Nat.card (N.subgroupOf K) := by
  let f := (QuotientGroup.mk' N).subgroupMap K
  have hker : f.ker = N.subgroupOf K := by
    ext x
    exact ⟨fun (h : f x = 1) => (QuotientGroup.eq_one_iff x.val).mp
      (show QuotientGroup.mk' N x.val = 1 from congrArg Subtype.val h),
      fun h => Subtype.ext (show QuotientGroup.mk' N x.val = 1 from (QuotientGroup.eq_one_iff x.val).mpr h)⟩
  have hi : f.ker.index = Nat.card (K.map (QuotientGroup.mk' N)) := by
    rw [Subgroup.index_ker,
      f.range_eq_top_of_surjective ((QuotientGroup.mk' N).subgroupMap_surjective K),
      Subgroup.card_top]
  rw [← hker, ← hi, Subgroup.index_mul_card]

open Classical in
/-- At a prime kernel a subgroup has either the order of its projection
or that order times the shared prime. -/
theorem card_eq_card_projected_mul_prime_kernel {G : Type*}
    [Group G] [Finite G] (N K : Subgroup G) [N.Normal]
    {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p) :
    Nat.card K = Nat.card (K.map (QuotientGroup.mk' N)) * (if N ≤ K then p else 1) := by
  rw [card_eq_card_projected_mul_kernel_intersection N K]
  congr 1
  by_cases hk : N ≤ K
  · rw [if_pos hk, ← hN]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hk).toEquiv
  · rw [if_neg hk]
    have hdiv := Subgroup.card_dvd_of_le (show N ⊓ K ≤ N from inf_le_left)
    rw [hN] at hdiv
    have hc : Nat.card (N ⊓ K : Subgroup G) = 1 := ((Nat.dvd_prime hp).mp hdiv).resolve_right (fun h =>
      hk ((Subgroup.eq_of_le_of_card_ge inf_le_left (hN.trans h.symm).le) ▸ inf_le_right))
    have he : N.subgroupOf K = (N ⊓ K).subgroupOf K := by
      ext x
      exact ⟨fun h => ⟨h, x.property⟩, fun h => h.1⟩
    rw [he]
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show N ⊓ K ≤ K from inf_le_right)).toEquiv).trans hc

/-- An order-preserving projected embedding lifts once each avoiding fiber
fits its corresponding model fiber. The unique lifts containing the prime
kernel are paired separately, without a splitting hypothesis. -/
theorem lift_prime_embedding_of_avoiding_fiber_comparison
    {G D : Type*} [Group G] [Finite G] [Group D] [Finite D]
    (H N : Subgroup G) [N.Normal] (M : Subgroup D) [M.Normal]
    {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p) (hM : Nat.card M = p)
    (havoid : ¬ N ≤ H) (hi : Nat.card (D ⧸ M) = (H.map (QuotientGroup.mk' N)).index)
    (e : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ↪ Subgroup (D ⧸ M))
    (he : ∀ J, Nat.card (e J) = (H.map (QuotientGroup.mk' N)).relIndex J.val)
    (hmatch : ∀ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val ∧ ¬ N ≤ K} ≤
        Nat.card {L : Subgroup D // L.map (QuotientGroup.mk' M) = e J ∧ ¬ M ≤ L}) :
    Nat.card D = H.index ∧ ∃ i : {K : Subgroup G // H ≤ K} ↪ Subgroup D,
      ∀ K, let J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} :=
        ⟨K.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.property⟩
      (i K).map (QuotientGroup.mk' M) = e J ∧ (M ≤ i K ↔ N ≤ K.val) ∧
        Nat.card (i K) = H.relIndex K.val := by
  classical
  let q := QuotientGroup.mk' N
  let r := QuotientGroup.mk' M
  let B := H.map q
  let I := {J : Subgroup (G ⧸ N) // B ≤ J}
  let S := {K : Subgroup G // H ≤ K}
  let f (K : S) : I := ⟨K.val.map q, Subgroup.map_mono K.property⟩
  let g (L : Subgroup D) := L.map r
  let U (J : I) := {K : Subgroup G // H ≤ K ∧ K.map q = J.val ∧ ¬ N ≤ K}
  let V (J : I) := {L : Subgroup D // L.map r = e J ∧ ¬ M ≤ L}
  let j (J : I) : U J ↪ V J := by
    let : Fintype (U J) := Fintype.ofFinite _
    let : Fintype (V J) := Fintype.ofFinite _
    exact (Function.Embedding.nonempty_of_card_le
      ((Nat.card_eq_fintype_card.symm.trans_le (hmatch J)).trans_eq Nat.card_eq_fintype_card)).some
  let F (J : I) := {K : S // f K = J}
  have hmap (J : I) (K : F J) : K.val.val.map q = J.val := congrArg Subtype.val K.property
  let lift (J : I) (K : F J) : {L // g L = e J} :=
    if h : N ≤ K.val.val then ⟨(e J).comap r,
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) (e J)⟩
    else ⟨(j J ⟨K.val.val, K.val.property, hmap J K, h⟩).val,
      (j J ⟨K.val.val, K.val.property, hmap J K, h⟩).property.1⟩
  have htag (J : I) (K : F J) : M ≤ (lift J K).val ↔ N ≤ K.val.val := by
    by_cases h : N ≤ K.val.val
    · simp only [lift, dif_pos h]
      exact iff_of_true (QuotientGroup.le_comap_mk' M (e J)) h
    · simp only [lift, dif_neg h]
      exact iff_of_false (j J ⟨K.val.val, K.val.property, hmap J K, h⟩).property.2 h
  have hinj (J : I) : Function.Injective (lift J) := by
    intro K L hh
    by_cases hk : N ≤ K.val.val
    · have hL : N ≤ L.val.val := (htag J L).mp (hh ▸ (htag J K).mpr hk)
      apply Subtype.ext
      apply Subtype.ext
      have hm := congrArg (Subgroup.comap q) ((hmap J K).trans (hmap J L).symm)
      simpa only [q, QuotientGroup.comap_map_mk', sup_eq_right.mpr hk, sup_eq_right.mpr hL] using hm
    · have hL : ¬ N ≤ L.val.val := fun h =>
        hk ((htag J K).mp (hh.symm ▸ (htag J L).mpr h))
      apply Subtype.ext
      apply Subtype.ext
      have hm := congrArg Subtype.val hh
      simp only [lift, dif_neg hk, dif_neg hL] at hm
      exact congrArg (fun z : U J => z.val) ((j J).injective (Subtype.ext hm))
  let k (J : I) : F J ↪ {L // g L = e J} := ⟨lift J, hinj J⟩
  let i := (Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans
    ((e.sigmaMap k).trans (Equiv.sigmaFiberEquiv g).toEmbedding)
  have hc : Nat.card D = H.index := by
    have hrel := quotient_relIndex_mul N (show H ≤ ⊤ from le_top)
    rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N), Subgroup.relIndex_top_right,
      Subgroup.relIndex_top_right, Subgroup.relIndex_top_left, mul_one, prime_kernel_factor hp N H hN,
      if_neg havoid] at hrel
    rw [← M.index_mul_card, Subgroup.index_eq_card, hi, hM, hrel]
  refine ⟨hc, i, ?_⟩
  intro K
  have himap : (i K).map r = e (f K) := (lift (f K) ⟨K, rfl⟩).property
  have hitag : M ≤ i K ↔ N ≤ K.val := htag (f K) ⟨K, rfl⟩
  refine ⟨himap, hitag, ?_⟩
  rw [card_eq_card_projected_mul_prime_kernel M (i K) hp hM, himap, he, hitag]
  have hr := prime_quotient_relIndex hp N hN K.property havoid
  by_cases h : N ≤ K.val
  · simpa only [if_pos h] using hr.1 h
  · simpa only [if_neg h, mul_one] using hr.2 h


open Classical in
/-- Relative homomorphisms descend across a noncentral prime kernel,
and across a central prime kernel their only possible extra factor is
the homomorphism count on the kernel. -/
theorem relative_hom_card_le_surjective_prime_factor {G Q A : Type*}
    [Group G] [Finite G] [Group Q] [Finite Q] [CommGroup A] [Finite A]
    (H : Subgroup G) (f : G →* Q) (hf : Function.Surjective f)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card f.ker = p) :
    Nat.card {g : G →* A // ∀ x ∈ H, g x = 1} ≤
      Nat.card {g : Q →* A // ∀ x ∈ H.map f, g x = 1} *
        (if f.ker ≤ Subgroup.center G then Nat.card (f.ker →* A) else 1) := by
  by_cases h : f.ker ≤ Subgroup.center G
  · rw [if_pos h, mul_comm]
    exact relative_hom_card_le_quotient_mul_kernel H f hf
  · rw [if_neg h, mul_one]
    have hmin (K : Subgroup G) (_ : K.Normal) (hK : K ≤ f.ker) : K = ⊥ ∨ K = f.ker := by
      have hd := Subgroup.card_dvd_of_le hK
      rw [hcard] at hd
      rcases (Nat.dvd_prime hp).mp hd with hh | hh
      · exact Or.inl (Subgroup.card_eq_one.mp hh)
      · exact Or.inr (Subgroup.eq_of_le_of_card_ge hK (hcard.trans hh.symm).le)
    exact (relative_hom_card_eq_of_maps_kill_kernel H f hf
      (fun g _ => minimal_normal_subgroup_le_ker_of_noncentral f.ker hmin h g)).le

/-- The order on the projected subgroup does not change the homomorphism
capacity available from precomposition by a surjection. -/
theorem hom_card_le_of_surjective {G Q A : Type*}
    [Group G] [Finite G] [Group Q] [Finite Q] [Group A] [Finite A]
    (f : G →* Q) (hf : Function.Surjective f) :
    Nat.card (Q →* A) ≤ Nat.card (G →* A) := by
  let : Finite (G →* A) := Finite.of_injective (fun g : G →* A => (g : G → A)) DFunLike.coe_injective
  apply Nat.card_le_card_of_injective (fun g : Q →* A => g.comp f)
  intro x y he
  apply MonoidHom.ext
  intro z
  obtain ⟨w, rfl⟩ := hf z
  exact DFunLike.congr_fun he w

open Classical in
/-- Matching avoiding fibers and retaining the homomorphism capacity of
the full lifts extends an exact relative homomorphism model. -/
theorem exact_relative_hom_model_of_prime_fiber_comparison
    {G D : Type} [Group G] [Finite G] [Group D] [Finite D]
    (H N : Subgroup G) [N.Normal] (M : Subgroup D) [M.Normal]
    {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p) (hM : Nat.card M = p)
    (havoid : ¬ N ≤ H) (hi : Nat.card (D ⧸ M) = (H.map (QuotientGroup.mk' N)).index)
    (e : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ↪ Subgroup (D ⧸ M))
    (he : ∀ J, Nat.card (e J) = (H.map (QuotientGroup.mk' N)).relIndex J.val)
    (hhom : ∀ (A : Type) [CommGroup A] [Finite A],
      ∀ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
        Nat.card {g : J.val →* A // ∀ x ∈ (H.map (QuotientGroup.mk' N)).subgroupOf J.val, g x = 1} ≤
          Nat.card (e J →* A))
    (hmatch : ∀ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val ∧ ¬ N ≤ K} ≤
        Nat.card {L : Subgroup D // L.map (QuotientGroup.mk' M) = e J ∧ ¬ M ≤ L})
    (hfull : ∀ (A : Type) [CommGroup A] [Finite A],
      ∀ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
        let K := J.val.comap (QuotientGroup.mk' N)
        Nat.card (e J →* A) * (if N.subgroupOf K ≤ Subgroup.center K then Nat.card (N →* A) else 1) ≤
          Nat.card ((e J).comap (QuotientGroup.mk' M) →* A)) :
    HasExactRelativeHomModel H := by
  let q := QuotientGroup.mk' N
  let r := QuotientGroup.mk' M
  let B := H.map q
  obtain ⟨hD, i, h_i⟩ := lift_prime_embedding_of_avoiding_fiber_comparison H N M hp hN hM havoid hi e he hmatch
  refine ⟨D, inferInstance, inferInstance, hD, i, fun K => (h_i K).2.2, ?_⟩
  intro A _ _ K
  let J : {J : Subgroup (G ⧸ N) // B ≤ J} := ⟨K.val.map q, Subgroup.map_mono K.property⟩
  let f : K.val →* J.val := q.subgroupMap K.val
  have hf : Function.Surjective f := q.subgroupMap_surjective K.val
  have hB : (H.subgroupOf K.val).map f = B.subgroupOf J.val := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨x, hx, hh⟩
      exact ⟨⟨x, K.property hx⟩, hx, Subtype.ext hh⟩
  have hk : f.ker = N.subgroupOf K.val := by
    ext x
    exact ⟨fun (h : f x = 1) => (QuotientGroup.eq_one_iff x.val).mp
      (show q x.val = 1 from congrArg Subtype.val h),
      fun h => Subtype.ext (show q x.val = 1 from (QuotientGroup.eq_one_iff x.val).mpr h)⟩
  have himap : (i K).map r = e J := (h_i K).1
  by_cases hNK : N ≤ K.val
  · have hcard : Nat.card f.ker = p := by
      rw [hk, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK).toEquiv, hN]
    have hs := relative_hom_card_le_surjective_prime_factor (A := A) (H.subgroupOf K.val) f hf hp hcard
    rw [hB, hk, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK).monoidHomCongrLeftEquiv] at hs
    have hK : J.val.comap q = K.val := (QuotientGroup.comap_map_mk' N K.val).trans (sup_eq_right.mpr hNK)
    have hMKi : M ≤ i K := (h_i K).2.1.mpr hNK
    have hKi : (e J).comap r = i K := by
      rw [← himap]
      exact (QuotientGroup.comap_map_mk' M (i K)).trans (sup_eq_right.mpr hMKi)
    have hm := hfull A J
    change _ * (if N.subgroupOf (J.val.comap q) ≤ Subgroup.center (J.val.comap q) then _ else _) ≤
      Nat.card ((e J).comap r →* A) at hm
    rw [hKi, hK] at hm
    exact hs.trans ((Nat.mul_le_mul_right _ (hhom A J)).trans hm)
  · have hd := Subgroup.card_dvd_of_le (show K.val ⊓ N ≤ N from inf_le_right)
    rw [hN] at hd
    have hc : Nat.card (K.val ⊓ N : Subgroup G) = 1 := ((Nat.dvd_prime hp).mp hd).resolve_right (fun h =>
      hNK (Subgroup.eq_of_le_of_card_ge inf_le_right (hN.trans h.symm).le ▸ inf_le_left))
    have hdis : Disjoint K.val N := disjoint_iff.mpr (Subgroup.card_eq_one.mp hc)
    have hker : f.ker ≤ H.subgroupOf K.val := by
      rw [hk]
      intro x hx
      have hx₀ : x.val = 1 := Subgroup.disjoint_def.mp hdis x.property hx
      change x.val ∈ H
      rw [hx₀]
      exact H.one_mem
    have hs := relative_hom_card_le_of_kernel_le (A := A) (H.subgroupOf K.val) f hf hker
    rw [hB] at hs
    have hm := hom_card_le_of_surjective (A := A) (r.subgroupMap (i K)) (r.subgroupMap_surjective (i K))
    rw [himap] at hm
    exact hs.trans ((hhom A J).trans hm)

/-- A section over a central fiber gives a direct product with the kernel. -/
noncomputable def central_preimage_mulEquiv_of_section {D : Type*} [Group D]
    (M : Subgroup D) [M.Normal] (J : Subgroup (D ⧸ M)) (s : J →* D)
    (hs : ∀ j, QuotientGroup.mk' M (s j) = j.val)
    (hM : M.subgroupOf (J.comap (QuotientGroup.mk' M)) ≤
      Subgroup.center (J.comap (QuotientGroup.mk' M))) :
    J × M ≃* J.comap (QuotientGroup.mk' M) := by
  let r := QuotientGroup.mk' M
  let L := J.comap r
  let t (j : J) : L := ⟨s j, show r (s j) ∈ J from hs j ▸ j.property⟩
  let u (m : M) : L := ⟨m.val, by
    change r m.val ∈ J
    have hr : r m.val = 1 := (QuotientGroup.eq_one_iff m.val).mpr m.property
    rw [hr]
    exact J.one_mem⟩
  have ht (x y : J) : t (x * y) = t x * t y := Subtype.ext (map_mul s x y)
  have hu (x y : M) : u (x * y) = u x * u y := rfl
  let f : J × M →* L :=
    { toFun := fun x => t x.1 * u x.2
      map_one' := Subtype.ext (by change s 1 * 1 = 1; simp)
      map_mul' := fun x y => by
        change t (x.1 * y.1) * u (x.2 * y.2) = (t x.1 * u x.2) * (t y.1 * u y.2)
        rw [ht, hu]
        have hc := Subgroup.mem_center_iff.mp
          (hM (show u x.2 ∈ M.subgroupOf L from x.2.property)) (t y.1)
        calc
          _ = t x.1 * (t y.1 * u x.2) * u y.2 := by group
          _ = _ := by rw [hc]; group }
  have hf (x : J × M) : r (f x).val = x.1.val := by
    change r (s x.1 * x.2.val) = x.1.val
    have hh : r x.2.val = 1 := (QuotientGroup.eq_one_iff _).mpr x.2.property
    rw [map_mul, hs, hh, mul_one]
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    have hxy : x.1 = y.1 := Subtype.ext ((hf x).symm.trans ((congrArg (fun z : L => r z.val) he).trans (hf y)))
    have hh : s x.1 * x.2.val = s y.1 * y.2.val := congrArg Subtype.val he
    rw [hxy] at hh
    exact Prod.ext hxy (Subtype.ext (mul_left_cancel hh))
  · intro x
    let j : J := ⟨r x.val, x.property⟩
    have hm : r ((s j)⁻¹ * x.val) = 1 := by rw [map_mul, map_inv, hs]; exact inv_mul_cancel _
    let m : M := ⟨(s j)⁻¹ * x.val, (QuotientGroup.eq_one_iff _).mp hm⟩
    exact ⟨(j, m), Subtype.ext (by change s j * ((s j)⁻¹ * x.val) = x.val; simp)⟩

/-- For a split model the full lift pays the extra homomorphism factor
whenever the model kernel is central over the projected subgroup. -/
theorem exact_relative_hom_model_of_split_prime_fiber_comparison
    {G D : Type} [Group G] [Finite G] [Group D] [Finite D]
    (H N : Subgroup G) [N.Normal] (M : Subgroup D) [M.Normal]
    {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p) (hM : Nat.card M = p)
    (havoid : ¬ N ≤ H) (hi : Nat.card (D ⧸ M) = (H.map (QuotientGroup.mk' N)).index)
    (e : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ↪ Subgroup (D ⧸ M))
    (he : ∀ J, Nat.card (e J) = (H.map (QuotientGroup.mk' N)).relIndex J.val)
    (hhom : ∀ (A : Type) [CommGroup A] [Finite A],
      ∀ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
        Nat.card {g : J.val →* A // ∀ x ∈ (H.map (QuotientGroup.mk' N)).subgroupOf J.val, g x = 1} ≤
          Nat.card (e J →* A))
    (hmatch : ∀ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val ∧ ¬ N ≤ K} ≤
        Nat.card {L : Subgroup D // L.map (QuotientGroup.mk' M) = e J ∧ ¬ M ≤ L})
    (s : D ⧸ M →* D) (hs : ∀ x, QuotientGroup.mk' M (s x) = x)
    (hcentral : ∀ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
      let K := J.val.comap (QuotientGroup.mk' N)
      let L := (e J).comap (QuotientGroup.mk' M)
      N.subgroupOf K ≤ Subgroup.center K → M.subgroupOf L ≤ Subgroup.center L) :
    HasExactRelativeHomModel H := by
  classical
  apply exact_relative_hom_model_of_prime_fiber_comparison H N M hp hN hM havoid hi e he hhom hmatch
  intro A _ _ J
  let K := J.val.comap (QuotientGroup.mk' N)
  let r := QuotientGroup.mk' M
  let L := (e J).comap r
  change Nat.card (e J →* A) * (if N.subgroupOf K ≤ Subgroup.center K then Nat.card (N →* A) else 1)
    ≤ Nat.card (L →* A)
  by_cases hc : N.subgroupOf K ≤ Subgroup.center K
  · rw [if_pos hc]
    let f := central_preimage_mulEquiv_of_section M (e J) (s.comp (e J).subtype) (fun x => hs x.val)
      (hcentral J hc)
    let : Fact p.Prime := ⟨hp⟩
    let : IsCyclic N := isCyclic_of_prime_card hN
    let : IsCyclic M := isCyclic_of_prime_card hM
    let n : N ≃* M := (zmodCyclicMulEquiv (inferInstance : IsCyclic N)).symm.trans
      ((ZMod.ringEquivCongr (hN.trans hM.symm)).toAddEquiv.toMultiplicative.trans
        (zmodCyclicMulEquiv (inferInstance : IsCyclic M)))
    rw [Nat.card_congr n.monoidHomCongrLeftEquiv, ← Nat.card_congr f.monoidHomCongrLeftEquiv]
    let e' : ((e J × M) →* A) ≃ ((e J →* A) × (M →* A)) :=
      { toFun := fun f => (f.comp (MonoidHom.inl _ _), f.comp (MonoidHom.inr _ _))
        invFun := fun f => f.1.coprod f.2
        left_inv := MonoidHom.coprod_unique
        right_inv := fun f => Prod.ext (MonoidHom.coprod_comp_inl _ _) (MonoidHom.coprod_comp_inr _ _) }
    rw [Nat.card_congr e', Nat.card_prod]
  · rw [if_neg hc, mul_one]
    let f : L →* e J := (r.comp L.subtype).codRestrict (e J) (fun x => x.property)
    apply hom_card_le_of_surjective f
    intro x
    have hx : r (s x.val) ∈ e J := by
      rw [show r (s x.val) = x.val from hs x.val]
      exact x.property
    exact ⟨⟨s x.val, hx⟩, Subtype.ext (hs x.val)⟩

/-- The full lift in a prime quotient fiber is unique. All other lifts
avoid the kernel. -/
theorem prime_quotient_fiber_card_eq_avoiding_add_one {G : Type*}
    [Group G] [Finite G] (H N : Subgroup G) [N.Normal]
    (J : Subgroup (G ⧸ N)) (hHJ : H.map (QuotientGroup.mk' N) ≤ J) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J} =
      Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ ¬ N ≤ K} + 1 := by
  classical
  let q := QuotientGroup.mk' N
  let F := {K : Subgroup G // H ≤ K ∧ K.map q = J}
  let U := {K : Subgroup G // H ≤ K ∧ K.map q = J ∧ ¬ N ≤ K}
  let L : F := ⟨J.comap q, Subgroup.map_le_iff_le_comap.mp hHJ,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) J⟩
  let f (K : F) : Option U :=
    if h : N ≤ K.val then none
    else some ⟨K.val, K.property.1, K.property.2, h⟩
  let r (x : Option U) : F := x.elim L (fun K => ⟨K.val, K.property.1, K.property.2.1⟩)
  have he : Function.LeftInverse r f := by
    intro K
    by_cases h : N ≤ K.val
    · simp only [f, dif_pos h]
      apply Subtype.ext
      change J.comap q = K.val
      exact (congrArg (Subgroup.comap q) K.property.2.symm).trans
        ((QuotientGroup.comap_map_mk' N K.val).trans (sup_eq_right.mpr h))
    · simp only [f, dif_neg h]
      rfl
  have hf : Function.RightInverse r f := by
    intro x
    cases x with
    | none =>
      have h : N ≤ L.val := QuotientGroup.le_comap_mk' N J
      simp only [r, Option.elim, f, dif_pos h]
    | some K =>
      simp only [r, Option.elim, f, dif_neg K.property.2.2]
      rfl
  let : Fintype U := Fintype.ofFinite _
  change Nat.card F = Nat.card U + 1
  rw [Nat.card_congr (Equiv.ofBijective f ⟨he.injective, hf.surjective⟩),
    Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]

end LeftToSolve.MO242299
