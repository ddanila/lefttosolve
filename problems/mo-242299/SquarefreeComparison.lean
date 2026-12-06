import IntervalComparison
import RelativeCocycles

namespace LeftToSolve.MO242299

open scoped BigOperators

/-- A rank weight reads only divisibility by primes admitting a surjective
character trivial on the bottom. -/
def RankWeightRespectsMarks {G : Type*} [Group G] (H : Subgroup G) (w : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ,
    (∀ r : ℕ, r.Prime → (∃ χ : G →* Multiplicative (ZMod r),
      Function.Surjective χ ∧ ∀ h ∈ H, χ h = 1) → (r ∣ m ↔ r ∣ n)) →
    w m = w n

/-- Multiplying ranks by a fixed factor preserves support on the same marks. -/
theorem rankWeightRespectsMarks_mul {G : Type*} [Group G] (H : Subgroup G)
    {w : ℕ → ℕ} (hw : RankWeightRespectsMarks H w) (a : ℕ) :
    RankWeightRespectsMarks H (fun r => w (a * r)) := by
  intro m n hm
  apply hw
  intro r hr hmark
  simpa only [hr.dvd_mul] using or_congr_right (hm r hr hmark)

/-- The transferred scalar rank weight reads only the marks supporting
the original weight and the prime characters of the scalar action. -/
theorem scalarRankWeight_respects_marks {G F : Type*} [Group G] [Finite G]
    [Field F] [Finite F] (H : Subgroup G) (ρ : G →* F ≃ₗ[F] F)
    (hH : ∀ h ∈ H, ρ h = 1) (p : ℕ) {w : ℕ → ℕ}
    (hw : RankWeightRespectsMarks H w) :
    RankWeightRespectsMarks H (scalarRankWeight p (Nat.card ρ.range) w) := by
  classical
  intro m n hm
  have hw₁ := hw m n hm
  have hw₂ : w (p * m) = w (p * n) := rankWeightRespectsMarks_mul H hw p m n hm
  have hcond : (∃ s : ℕ, s.Prime ∧ s ∣ Nat.card ρ.range ∧ s ∣ m) ↔
      (∃ s : ℕ, s.Prime ∧ s ∣ Nat.card ρ.range ∧ s ∣ n) := by
    constructor
    · rintro ⟨s, hs, hd, hsm⟩
      exact ⟨s, hs, hd, (hm s hs (prime_character_of_scalar_image H ρ hH hd)).mp hsm⟩
    · rintro ⟨s, hs, hd, hsn⟩
      exact ⟨s, hs, hd, (hm s hs (prime_character_of_scalar_image H ρ hH hd)).mpr hsn⟩
  unfold scalarRankWeight
  rw [hw₁, hw₂]
  by_cases h : ∃ s : ℕ, s.Prime ∧ s ∣ Nat.card ρ.range ∧ s ∣ m
  · rw [if_pos h, if_pos (hcond.mp h)]
  · rw [if_neg h, if_neg (fun hn => h (hcond.mpr hn))]

private def quotientExtension {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    GroupExtension N G (G ⧸ N) where
  inl := N.subtype
  rightHom := QuotientGroup.mk' N
  inl_injective := Subtype.coe_injective
  range_inl_eq_ker_rightHom := by rw [Subgroup.range_subtype, QuotientGroup.ker_mk']
  rightHom_surjective := QuotientGroup.mk'_surjective N

/-- The nonnormal-intersection step lifts a marked comparison from the
quotient and normalizer intervals through a minimal normal prime-power layer. -/
theorem lift_marked_nonnormal_intersection {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] {p a : ℕ} (hp : p.Prime) (hN : Nat.card N = p ^ a)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hs : Squarefree H.index) (hnon : ¬ (H ⊓ N).Normal)
    [Fintype {K : Subgroup G // H ≤ K}]
    [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}]
    [Fintype {L : Subgroup (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) //
      H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) ≤ L}]
    (w : ℕ → ℕ) (hw : ∀ ⦃m n⦄, m ∣ n → w m ≤ w n) (hmark : RankWeightRespectsMarks H w)
    (upper : HasMarkedRankComparison (H.map (QuotientGroup.mk' N)) w)
    (lower : HasMarkedRankComparison
      (H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G))) w) :
    HasMarkedRankComparison H w := by
  classical
  have havoid : ¬ N ≤ H := by
    intro he
    exact hnon ((inf_eq_right.mpr he).symm ▸ (inferInstance : N.Normal))
  have hi := squarefree_layer_relIndex H N hp hN hs havoid
  have ⟨_, _, hindex⟩ := prime_layer_branch_indices H N hi hnon
  have hc : ¬ p ∣ (H.map (QuotientGroup.mk' N)).index := by
    intro h
    apply hp.ne_one
    apply Nat.isUnit_iff.mp
    apply hs p
    rw [← hindex]
    exact Nat.mul_dvd_mul_right h p
  have hpw (m : ℕ) : w (p * m) = w m := by
    apply hmark
    rintro r hr ⟨χ, hχ, hH⟩
    constructor
    · intro hd
      rcases hr.dvd_mul.mp hd with h | h
      · rcases (Nat.dvd_prime hp).mp h with h | h
        · exact (hr.ne_one h).elim
        · subst r
          exact (prime_character_impossible_of_nonnormal_intersection H N hmin hnon hp hc χ hχ hH).elim
      · exact h
    · intro hd
      exact dvd_mul_of_dvd_right hd p
  apply lift_weighted_prime_layer_nonnormal_intersection H N hp hi hnon w hw hpw
    (fun Γ _ => RetainsPrimeCharacters (Q := Γ) H)
  · obtain ⟨Γ, _, _, hsize, hret, hcount⟩ := upper
    exact ⟨Γ, inferInstance, inferInstance, hsize,
      padded_pgroup_quotient_retains_prime_characters (quotientExtension N) H hp hN hret, hcount⟩
  · obtain ⟨Γ, _, _, hsize, hret, hcount⟩ := lower
    exact ⟨Γ, inferInstance, inferInstance, hsize,
      padded_subgroup_retains_prime_characters H _ hret, hcount⟩

/-- Restricting a weight to divisors of the new index loses no relevant ranks.
It respects the new marks if every old mark dividing that index is retained. -/
theorem rankWeightRespectsMarks_gcd {G T : Type*} [Group G] [Group T]
    (H : Subgroup G) (L : Subgroup T) (w : ℕ → ℕ) (hw : RankWeightRespectsMarks H w)
    (transfer : ∀ r : ℕ, r.Prime → r ∣ L.index →
      (∃ χ : G →* Multiplicative (ZMod r), Function.Surjective χ ∧ ∀ h ∈ H, χ h = 1) →
      ∃ ψ : T →* Multiplicative (ZMod r), Function.Surjective ψ ∧ ∀ t ∈ L, ψ t = 1) :
    RankWeightRespectsMarks L (fun n => w (n.gcd L.index)) := by
  intro m n h
  apply hw
  intro r hr hm
  by_cases hd : r ∣ L.index
  · have hh := h r hr (transfer r hr hd hm)
    constructor
    · intro he
      exact Nat.dvd_gcd (hh.mp (he.trans (Nat.gcd_dvd_left _ _))) hd
    · intro he
      exact Nat.dvd_gcd (hh.mpr (he.trans (Nat.gcd_dvd_left _ _))) hd
  · exact iff_of_false (fun he => hd (he.trans (Nat.gcd_dvd_right _ _)))
      (fun he => hd (he.trans (Nat.gcd_dvd_right _ _)))

open Classical in
/-- The interval and model have the same weighted sums after clipping to
divisors of the bottom index. -/
theorem markedRankComparison_of_gcd {G : Type} [Group G] (H : Subgroup G)
    [Fintype {K : Subgroup G // H ≤ K}] (w : ℕ → ℕ)
    (h : HasMarkedRankComparison H (fun n => w (n.gcd H.index))) :
    HasMarkedRankComparison H w := by
  obtain ⟨Q, _, _, hsize, hret, hcount⟩ := h
  refine ⟨Q, inferInstance, inferInstance, hsize, hret, ?_⟩
  have he (K : {K : Subgroup G // H ≤ K}) :
      (H.relIndex K.val).gcd H.index = H.relIndex K.val :=
    Nat.gcd_eq_left_iff_dvd.mpr (Subgroup.relIndex_dvd_index_of_le K.property)
  have he' (J : Subgroup Q) : (Nat.card J).gcd H.index = Nat.card J := by
    rw [← hsize]
    exact Nat.gcd_eq_left_iff_dvd.mpr (by
      simpa only [Subgroup.card_top] using Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top))
  simpa only [he, he'] using hcount

/-- All marked and divisibility-monotone weights admit the comparison. -/
def HasAllMarkedRankComparisons {G : Type} [Group G] (H : Subgroup G)
    [Fintype {K : Subgroup G // H ≤ K}] : Prop :=
  ∀ w : ℕ → ℕ, (∀ ⦃m n⦄, m ∣ n → w m ≤ w n) → RankWeightRespectsMarks H w →
    HasMarkedRankComparison H w

/-- The marked normalizer branch uses only weights supported by the marks
of each smaller interval. -/
theorem lift_all_marked_nonnormal_intersection {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] {p a : ℕ} (hp : p.Prime) (hN : Nat.card N = p ^ a)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hs : Squarefree H.index) (hnon : ¬ (H ⊓ N).Normal)
    [Fintype {K : Subgroup G // H ≤ K}]
    [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}]
    [Fintype {L : Subgroup (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) //
      H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) ≤ L}]
    (upper : HasAllMarkedRankComparisons (H.map (QuotientGroup.mk' N)))
    (lower : HasAllMarkedRankComparisons
      (H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)))) :
    HasAllMarkedRankComparisons H := by
  intro w hw hmark
  let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
  let L := H.subgroupOf T
  let Q := H.map (QuotientGroup.mk' N)
  have havoid : ¬ N ≤ H := by
    intro he
    exact hnon ((inf_eq_right.mpr he).symm ▸ (inferInstance : N.Normal))
  have hi := squarefree_layer_relIndex H N hp hN hs havoid
  have ⟨_, hlindex, hqindex⟩ := prime_layer_branch_indices H N hi hnon
  apply lift_marked_nonnormal_intersection H N hp hN hmin hs hnon w hw hmark
  · apply markedRankComparison_of_gcd Q
    apply upper _ (fun _ _ h => hw (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans h) (Nat.gcd_dvd_right _ _)))
    apply rankWeightRespectsMarks_gcd H Q w hmark
    rintro r hr hd ⟨χ, hχ, hH⟩
    have hrp : r ≠ p := by
      intro he
      have hd' : p ∣ Q.index := he ▸ hd
      apply hp.ne_one
      apply Nat.isUnit_iff.mp
      apply hs p
      rw [← hqindex]
      exact Nat.mul_dvd_mul_right hd' p
    have hc : r.Coprime (Nat.card N) := by
      rw [hN]
      exact ((Nat.coprime_primes hr hp).mpr hrp).pow_right _
    obtain ⟨ψ, hψ, hbottom, _⟩ :=
      prime_character_descends_of_coprime (quotientExtension N) H hr hc χ hχ hH
    exact ⟨ψ, hψ, hbottom⟩
  · apply markedRankComparison_of_gcd L
    apply lower _ (fun _ _ h => hw (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans h) (Nat.gcd_dvd_right _ _)))
    apply rankWeightRespectsMarks_gcd H L w hmark
    rintro r hr hd ⟨χ, hχ, hH⟩
    rcases prime_character_restrict_or_dvd_index T hr χ hχ with hsurj | he
    · exact ⟨χ.comp T.subtype, hsurj, fun t ht => hH t.val ht⟩
    · exfalso
      apply hr.ne_one
      apply Nat.isUnit_iff.mp
      apply hs r
      rw [← hlindex]
      exact Nat.mul_dvd_mul hd he

open Classical in
/-- Quotienting by a normal subgroup contained in the bottom preserves
weighted ranks and every prime character trivial on the bottom. -/
theorem lift_all_marked_quotient_of_le {G : Type} [Group G] (H N : Subgroup G) [N.Normal]
    (hNH : N ≤ H) [Fintype {K : Subgroup G // H ≤ K}]
    [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}]
    (comparison : HasAllMarkedRankComparisons (H.map (QuotientGroup.mk' N))) :
    HasAllMarkedRankComparisons H := by
  classical
  intro w hw hmark
  let f := QuotientGroup.mk' N
  let B := H.map f
  have hfk : f.ker = N := QuotientGroup.ker_mk' N
  have hdesc (r : ℕ) (χ : G →* Multiplicative (ZMod r)) (hχ : Function.Surjective χ)
      (hχH : ∀ h ∈ H, χ h = 1) :
      ∃ ψ : G ⧸ N →* Multiplicative (ZMod r), Function.Surjective ψ ∧ ∀ b ∈ B, ψ b = 1 := by
    have hk : f.ker ≤ χ.ker := hfk.symm ▸ hNH.trans (fun h hh => hχH h hh)
    let ψ := f.liftOfSurjective (QuotientGroup.mk'_surjective N) ⟨χ, hk⟩
    have he (x : G) : ψ (f x) = χ x := by simp [ψ]
    refine ⟨ψ, ?_, ?_⟩
    · intro y
      obtain ⟨x, rfl⟩ := hχ y
      exact ⟨f x, he x⟩
    · rintro b ⟨x, hx, rfl⟩
      exact (he x).trans (hχH x hx)
  have hBmark : RankWeightRespectsMarks B w := by
    intro m n hm
    apply hmark
    rintro r hr ⟨χ, hχ, hχH⟩
    exact hm r hr (hdesc r χ hχ hχH)
  obtain ⟨Q, _, _, hsize, hret, hcount⟩ := comparison w hw hBmark
  have hindex : B.index = H.index :=
    H.index_map_eq (QuotientGroup.mk'_surjective N) (hfk.symm ▸ hNH)
  let e : {K : Subgroup G // H ≤ K} ≃ {J : Subgroup (G ⧸ N) // B ≤ J} :=
    { toFun := fun K => ⟨K.val.map f, Subgroup.map_mono K.property⟩
      invFun := fun J => ⟨J.val.comap f, Subgroup.map_le_iff_le_comap.mp J.property⟩
      left_inv := fun K => Subtype.ext (by
        change (K.val.map f).comap f = K.val
        rw [Subgroup.comap_map_eq, hfk, sup_eq_left.mpr (hNH.trans K.property)])
      right_inv := fun J => Subtype.ext
        (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) J.val) }
  have hrank (K : {K : Subgroup G // H ≤ K}) : B.relIndex (e K).val = H.relIndex K.val := by
    change (H.map f).relIndex (K.val.map f) = _
    rw [Subgroup.relIndex_map_map, hfk, sup_eq_left.mpr hNH, sup_eq_left.mpr (hNH.trans K.property)]
  have heq : (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) =
      ∑ J : {J : Subgroup (G ⧸ N) // B ≤ J}, w (B.relIndex J.val) := by
    simpa only [Function.comp_apply, hrank] using (Equiv.sum_comp e fun J => w (B.relIndex J.val))
  refine ⟨Q, inferInstance, inferInstance, hsize.trans hindex, ?_, heq.trans_le hcount⟩
  intro r hr χ hχ hχH
  obtain ⟨ψ, hψ, hψH⟩ := hdesc r χ hχ hχH
  exact hret r hr ψ hψ hψH

open Classical in
/-- The subgroup lattice itself compares the interval above the trivial bottom. -/
theorem all_marked_comparisons_bot {G : Type} [Group G] [Finite G]
    [Fintype {K : Subgroup G // (⊥ : Subgroup G) ≤ K}] :
    HasAllMarkedRankComparisons (⊥ : Subgroup G) := by
  classical
  intro w _ _
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let e : {K : Subgroup G // (⊥ : Subgroup G) ≤ K} ≃ Subgroup G :=
    Equiv.subtypeUnivEquiv fun _ => bot_le
  have he (K : {K : Subgroup G // (⊥ : Subgroup G) ≤ K}) : e K = K.val := rfl
  refine ⟨G, inferInstance, inferInstance, Subgroup.index_bot.symm, ?_, ?_⟩
  · intro r hr χ hχ _
    exact ⟨χ, hχ⟩
  · simpa only [Function.comp_apply, he, Subgroup.relIndex_bot_left] using
      (Equiv.sum_comp e fun K => w (Nat.card K)).le

/-- A normal bottom admits all marked comparisons via its quotient group. -/
theorem all_marked_comparisons_normal {G : Type} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal] [Fintype {K : Subgroup G // H ≤ K}] :
    HasAllMarkedRankComparisons H := by
  classical
  let : Fintype {J : Subgroup (G ⧸ H) // H.map (QuotientGroup.mk' H) ≤ J} := Fintype.ofFinite _
  apply lift_all_marked_quotient_of_le H H le_rfl
  have h (B : Subgroup (G ⧸ H)) (he : B = ⊥) :
      ∀ [Fintype {K : Subgroup (G ⧸ H) // B ≤ K}], HasAllMarkedRankComparisons B := by
    subst B
    intro _
    exact all_marked_comparisons_bot
  exact h _ (QuotientGroup.map_mk'_self H)

/-- The avoided prime cyclic layer lifts comparisons that need only be
available for weights supported by the quotient marks. -/
theorem lift_all_marked_avoided_prime_layer {E G : Type} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (hs : Squarefree (B.map S.rightHom).index) (hc : ¬ p ∣ (B.map S.rightHom).index)
    (comparison : HasAllMarkedRankComparisons (B.map S.rightHom)) :
    HasAllMarkedRankComparisons B := by
  classical
  intro w hw hmark
  let H := B.map S.rightHom
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
  have transfer (r : ℕ) (hr : r.Prime) (hdvd : r ∣ H.index)
      (hm : ∃ χ : E →* Multiplicative (ZMod r), Function.Surjective χ ∧ ∀ b ∈ B, χ b = 1) :
      ∃ ψ : G →* Multiplicative (ZMod r), Function.Surjective ψ ∧ ∀ h ∈ H, ψ h = 1 := by
    obtain ⟨χ, hχ, hB⟩ := hm
    have hrp : r ≠ p := fun he => hc (he ▸ hdvd)
    obtain ⟨ψ, hψ, hbot, _⟩ := prime_character_descends S B hp hr hcard hrp χ hχ hB
    exact ⟨ψ, hψ, hbot⟩
  have hweight := rankWeightRespectsMarks_gcd B H w hmark transfer
  have hfull := rankWeightRespectsMarks_gcd B H (fun r => w (p * r))
    (rankWeightRespectsMarks_mul B hmark p) transfer
  have gcd_mono ⦃m n : ℕ⦄ (h : m ∣ n) : m.gcd H.index ∣ n.gcd H.index :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans h) (Nat.gcd_dvd_right _ _)
  apply lift_squarefree_prime_layer S B hd hs hc w
  · intro _
    apply markedRankComparison_of_gcd H
    apply comparison _ (fun _ _ h => Nat.add_le_add (hw (Nat.mul_dvd_mul_left p (gcd_mono h))) (hw (gcd_mono h)))
    intro m n hm
    exact congrArg₂ (· + ·) (hfull m n hm) (hweight m n hm)
  · intro hH
    let ρ := linearizeZModAction p (quotientConjAction S)
    have hρ : ∀ h ∈ H, ρ h = 1 :=
      fun h hh => (linearized_quotientConjAction_eq_one S h).mpr (hH h hh)
    apply markedRankComparison_of_gcd H
    apply comparison _ (fun _ _ h => scalarRankWeight_mono_dvd hp hw (gcd_mono h))
    intro m n hm
    have he := hweight m n hm
    have hf := hfull m n hm
    change w (m.gcd H.index) = w (n.gcd H.index) at he
    change w (p * m.gcd H.index) = w (p * n.gcd H.index) at hf
    have hg (r : ℕ) (hr : r.Prime) (hd : r ∣ Nat.card ρ.range) :
        r ∣ m.gcd H.index ↔ r ∣ n.gcd H.index := by
      have h := hm r hr (prime_character_of_scalar_image H ρ hρ hd)
      exact ⟨fun hdiv => Nat.dvd_gcd (h.mp (hdiv.trans (Nat.gcd_dvd_left _ _)))
        (hdiv.trans (Nat.gcd_dvd_right _ _)),
        fun hdiv => Nat.dvd_gcd (h.mpr (hdiv.trans (Nat.gcd_dvd_left _ _)))
          (hdiv.trans (Nat.gcd_dvd_right _ _))⟩
    have hcond : (∃ r : ℕ, r.Prime ∧ r ∣ Nat.card ρ.range ∧ r ∣ m.gcd H.index) ↔
        (∃ r : ℕ, r.Prime ∧ r ∣ Nat.card ρ.range ∧ r ∣ n.gcd H.index) :=
      ⟨fun ⟨r, hr, hd, hm⟩ => ⟨r, hr, hd, (hg r hr hd).mp hm⟩,
        fun ⟨r, hr, hd, hn⟩ => ⟨r, hr, hd, (hg r hr hd).mpr hn⟩⟩
    change scalarRankWeight p (Nat.card ρ.range) w (m.gcd H.index) =
      scalarRankWeight p (Nat.card ρ.range) w (n.gcd H.index)
    unfold scalarRankWeight
    rw [he, hf]
    by_cases h : ∃ r : ℕ, r.Prime ∧ r ∣ Nat.card ρ.range ∧ r ∣ m.gcd H.index
    · rw [if_pos h, if_pos (hcond.mp h)]
    · rw [if_neg h, if_neg (fun hn => h (hcond.mpr hn))]

/-- At squarefree index, an avoided normal subgroup of prime order falls
under the marked prime-layer comparison. -/
theorem lift_all_marked_normal_prime {E : Type} [Group E] [Finite E] (B N : Subgroup E)
    [N.Normal] {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p)
    (hs : Squarefree B.index) (havoid : ¬ N ≤ B)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup (E ⧸ N) // B.map (QuotientGroup.mk' N) ≤ J}]
    (comparison : HasAllMarkedRankComparisons (B.map (QuotientGroup.mk' N))) :
    HasAllMarkedRankComparisons B := by
  let : Fact p.Prime := ⟨hp⟩
  let S := primeCyclicQuotientExtension N hp hN
  obtain ⟨hd, hs', hc⟩ := squarefree_primeCyclicQuotient B N hp hN hs havoid
  let : Fintype {J : Subgroup (E ⧸ N) // B.map S.rightHom ≤ J} := by
    change Fintype {J : Subgroup (E ⧸ N) // B.map (QuotientGroup.mk' N) ≤ J}
    infer_instance
  have hk : S.rightHom.ker = N := QuotientGroup.ker_mk' N
  exact lift_all_marked_avoided_prime_layer S B (hk.symm ▸ hd) hs' hc comparison

/-- A nontrivial finite solvable group has a minimal normal layer of
prime-power order. -/
theorem exists_minimal_normal_prime_power (G : Type*) [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ (N : Subgroup G) (_ : N.Normal), N ≠ ⊥ ∧
      (∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) ∧
      ∃ (p a : ℕ), p.Prime ∧ Nat.card N = p ^ a := by
  classical
  have hex : ∃ n : ℕ, ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Nat.card N = n :=
    ⟨_, ⊤, inferInstance, top_ne_bot, rfl⟩
  obtain ⟨N, hN, hn, hsize⟩ := Nat.find_spec hex
  let : N.Normal := hN
  have hmin (M : Subgroup G) (hm : M.Normal) (hMN : M ≤ N) : M = ⊥ ∨ M = N := by
    by_cases h : M = ⊥
    · exact Or.inl h
    · exact Or.inr (Subgroup.eq_of_le_of_card_ge hMN
        (hsize ▸ Nat.find_min' hex ⟨M, hm, h, rfl⟩))
  have hcomm : IsMulCommutative N := by
    apply Subgroup.commutator_self_eq_bot_iff.mp
    have hc := Group.IsSolvable.commutator_lt_of_ne_bot hn
    exact (hmin ⁅N, N⁆ inferInstance hc.le).resolve_right (ne_of_lt hc)
  let : IsMulCommutative N := hcomm
  have hcard : Nat.card N ≠ 1 := fun h => hn (Subgroup.card_eq_one.mp h)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hcard
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p N := default
  let M := (P : Subgroup N).map N.subtype
  let : (P : Subgroup N).Characteristic := P.characteristic_of_normal inferInstance
  have hMN : M ≤ N := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hMcard : Nat.card M = Nat.card (P : Subgroup N) := by
    exact (Nat.card_congr ((P : Subgroup N).equivMapOfInjective N.subtype N.subtype_injective)).symm
  have hpP : p ∣ Nat.card (P : Subgroup N) := by
    have h : p ∣ Nat.card (P : Subgroup N) * (P : Subgroup N).index :=
      (P : Subgroup N).card_mul_index.symm ▸ hd
    exact (hp.dvd_mul.mp h).resolve_right P.not_dvd_index
  have hMe : M = N := by
    refine (hmin M inferInstance hMN).resolve_left ?_
    intro h
    rw [← hMcard, h, Subgroup.card_bot] at hpP
    exact hp.ne_one (Nat.dvd_one.mp hpP)
  obtain ⟨a, ha⟩ := P.isPGroup'.exists_card_eq
  exact ⟨N, hN, hn, hmin, p, a, hp, hMe ▸ hMcard.trans ha⟩

/-- Every squarefree interval of a finite solvable group has a weighted
comparison retaining its bottom-trivial prime characters. -/
theorem all_marked_comparisons_solvable_squarefree {G : Type} [Group G] [Finite G]
    [Group.IsSolvable G] (H : Subgroup G) [Fintype {K : Subgroup G // H ≤ K}]
    (hs : Squarefree H.index) : HasAllMarkedRankComparisons H := by
  classical
  suffices hall : ∀ (n : ℕ) (E : Type) [Group E] [Finite E] [Group.IsSolvable E]
      (B : Subgroup E) [Fintype {K : Subgroup E // B ≤ K}],
      Nat.card E = n → Squarefree B.index → HasAllMarkedRankComparisons B from
    hall (Nat.card G) G H rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ _ B _ hn hs
    rcases subsingleton_or_nontrivial E with hsub | hnontriv
    · have hB : B = ⊤ := top_unique fun g _ => by
        rw [hsub.elim g 1]
        exact B.one_mem
      let : B.Normal := hB.symm ▸ (inferInstance : (⊤ : Subgroup E).Normal)
      exact all_marked_comparisons_normal B
    · let : Nontrivial E := hnontriv
      obtain ⟨N, _, hN, hmin, p, a, hp, hsize⟩ := exists_minimal_normal_prime_power E
      have qcomp (L : Subgroup E) [L.Normal] (hL : L ≠ ⊥)
          [Fintype {J : Subgroup (E ⧸ L) // B.map (QuotientGroup.mk' L) ≤ J}] :
          HasAllMarkedRankComparisons (B.map (QuotientGroup.mk' L)) := by
        have hlt : Nat.card (E ⧸ L) < n := by
          rw [← Subgroup.index_eq_card, ← hn, ← L.card_mul_index]
          exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero L.index_ne_zero_of_finite)
            ((Subgroup.one_lt_card_iff_ne_bot L).mpr hL)
        exact ih (Nat.card (E ⧸ L)) hlt (E ⧸ L) _ rfl
          (Squarefree.squarefree_of_dvd (B.index_map_dvd (QuotientGroup.mk'_surjective L)) hs)
      let : Fintype {J : Subgroup (E ⧸ N) // B.map (QuotientGroup.mk' N) ≤ J} :=
        Fintype.ofFinite _
      by_cases hNB : N ≤ B
      · exact lift_all_marked_quotient_of_le B N hNB (qcomp N hN)
      · by_cases hBN : (B ⊓ N).Normal
        · by_cases he : B ⊓ N = ⊥
          · have hpN := squarefree_layer_relIndex B N hp hsize hs hNB
            rw [← Subgroup.inf_relIndex_right B N, he, Subgroup.relIndex_bot_left] at hpN
            exact lift_all_marked_normal_prime B N hp hpN hs hNB (qcomp N hN)
          · let : (B ⊓ N).Normal := hBN
            let : Fintype {J : Subgroup (E ⧸ (B ⊓ N : Subgroup E)) //
                B.map (QuotientGroup.mk' (B ⊓ N)) ≤ J} := Fintype.ofFinite _
            exact lift_all_marked_quotient_of_le B (B ⊓ N) inf_le_left (qcomp (B ⊓ N) he)
        · let T := Subgroup.normalizer ((B ⊓ N : Subgroup E) : Set E)
          let : Fintype {L : Subgroup T // B.subgroupOf T ≤ L} := Fintype.ofFinite _
          have hT : T ≠ ⊤ := fun he => hBN (Subgroup.normalizer_eq_top_iff.mp he)
          have hBT : B ≤ T := by
            apply Subgroup.le_normalizer_iff.mpr
            intro b hb x hx
            exact ⟨B.mul_mem (B.mul_mem hb hx.1) (B.inv_mem hb),
              (inferInstance : N.Normal).conj_mem x hx.2 b⟩
          have hlt : Nat.card T < n := by
            rw [← hn, ← T.card_mul_index]
            exact lt_mul_of_one_lt_right Nat.card_pos (T.one_lt_index_of_ne_top hT)
          exact lift_all_marked_nonnormal_intersection B N hp hsize hmin hs hBN (qcomp N hN)
            (ih (Nat.card T) hlt T (B.subgroupOf T) rfl
              (Squarefree.squarefree_of_dvd
                (Subgroup.relIndex_dvd_index_of_le hBT) hs))

/-- The subgroup-count comparison in MO 242299 holds for every squarefree
index in a finite solvable group. -/
theorem solvable_squarefree_interval_comparison {G : Type} [Group G] [Finite G]
    [Group.IsSolvable G] (H : Subgroup G) (hs : Squarefree H.index) :
    ∃ (Q : Type) (_ : Group Q), Nat.card Q = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Q) := by
  classical
  let : Fintype {K : Subgroup G // H ≤ K} := Fintype.ofFinite _
  obtain ⟨Q, _, _, hsize, _, hcount⟩ :=
    all_marked_comparisons_solvable_squarefree H hs (fun _ => 1)
      (fun _ _ _ => le_rfl) (fun _ _ _ => rfl)
  refine ⟨Q, inferInstance, hsize, ?_⟩
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Nat.card_eq_fintype_card, Nat.cast_id] using hcount

end LeftToSolve.MO242299
