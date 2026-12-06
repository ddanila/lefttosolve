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

open Classical in
/-- The comparison has the required order, retains prime characters, and
dominates the weighted interval. -/
def HasMarkedRankComparison {G : Type} [Group G] (H : Subgroup G)
    [Fintype {K : Subgroup G // H ≤ K}] (w : ℕ → ℕ) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Fintype (Subgroup Q)),
    Nat.card Q = H.index ∧ RetainsPrimeCharacters (Q := Q) H ∧
      (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
        ∑ J : Subgroup Q, w (Nat.card J)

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

end LeftToSolve.MO242299
