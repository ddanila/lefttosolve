import CoprimePrimePowerComparison
import SquarefreeComparison
import Mathlib.GroupTheory.SchurZassenhaus

namespace LeftToSolve.MO242299

/-- A quotient of a minimally transitive interval is minimally transitive. -/
theorem minimally_transitive_map_of_surjective {G Q : Type*} [Group G] [Group Q]
    (H : Subgroup G) (f : G →* Q) (hf : Function.Surjective f)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    (P : Subgroup Q)
    (ht : ∀ g : Q, ∃ t ∈ P, ∃ h ∈ H.map f, t * h = g) : P = ⊤ := by
  have he := hmin (P.comap f) (transitive_preimage_of_factorization f H P ht)
  rw [← Subgroup.map_comap_eq_self_of_surjective hf P, he, Subgroup.map_top_of_surjective f hf]

/-- The layer and projected indices multiply to the original index. -/
theorem index_eq_layer_relIndex_mul_projected_index {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] :
    H.index = H.relIndex N * (H.map (QuotientGroup.mk' N)).index := by
  have hh := quotient_relIndex_mul N (show H ≤ ⊤ from le_top)
  rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N), Subgroup.relIndex_top_right,
    Subgroup.relIndex_top_right, Subgroup.relIndex_top_left, mul_one] at hh
  exact hh.symm.trans (mul_comm _ _)

/-- Every prime dividing the order of a minimally transitive solvable group
also divides the interval index. -/
theorem prime_dvd_index_of_minimally_transitive_solvable {G : Type} [Group G] [Finite G]
    [Group.IsSolvable G] (H : Subgroup G)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) : p ∣ H.index := by
  suffices hall : ∀ (n : ℕ) (E : Type) [Group E] [Finite E] [Group.IsSolvable E]
      (B : Subgroup E), Nat.card E = n →
      (∀ P : Subgroup E, (∀ g : E, ∃ t ∈ P, ∃ h ∈ B, t * h = g) → P = ⊤) →
      p ∣ Nat.card E → p ∣ B.index from hall (Nat.card G) G H rfl hmin hd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ _ B hn hminB hdE
    rcases subsingleton_or_nontrivial E with hsub | hnontriv
    · let : Unique E := uniqueOfSubsingleton 1
      rw [Nat.card_unique] at hdE
      exact (hp.ne_one (Nat.dvd_one.mp hdE)).elim
    let : Nontrivial E := hnontriv
    obtain ⟨N, _, hN, _, q, a, hq, hsize⟩ := exists_minimal_normal_prime_power E
    let f := QuotientGroup.mk' N
    have hf := QuotientGroup.mk'_surjective N
    have hlt : Nat.card (E ⧸ N) < n := by
      rw [← Subgroup.index_eq_card, ← hn, ← N.card_mul_index]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)
        ((Subgroup.one_lt_card_iff_ne_bot N).mpr hN)
    by_contra hb
    have hpQ : ¬ p ∣ Nat.card (E ⧸ N) := fun h =>
      hb ((ih _ hlt (E ⧸ N) (B.map f) rfl
        (minimally_transitive_map_of_surjective B f hf hminB) h).trans (B.index_map_dvd hf))
    have hpN : p ∣ Nat.card N := by
      rw [← N.card_mul_index] at hdE
      exact (hp.dvd_mul.mp hdE).resolve_right hpQ
    have hqp : p = q := Nat.prime_eq_prime_of_dvd_pow hp hq (hsize ▸ hpN)
    have hsize' : Nat.card N = p ^ a := hqp.symm ▸ hsize
    have hrel : B.relIndex N ∣ B.index :=
      ⟨(B.map f).index, index_eq_layer_relIndex_mul_projected_index B N⟩
    obtain ⟨b, _, hpow⟩ := (Nat.dvd_prime_pow hp).mp (hsize' ▸ B.relIndex_dvd_card N)
    have hb0 : b = 0 := by
      by_contra hne
      exact hb ((show p ∣ p ^ b from dvd_pow_self p hne).trans (hpow ▸ hrel))
    have hNB : N ≤ B := Subgroup.relIndex_eq_one.mp (by simpa [hb0] using hpow)
    have hcop : (Nat.card N).Coprime N.index := by
      rw [hsize']
      exact (hp.coprime_iff_not_dvd.mpr hpQ).pow_left _
    obtain ⟨P, hP⟩ := Subgroup.exists_left_complement'_of_coprime hcop
    have htop : P = ⊤ := hminB P (fun g => by
      obtain ⟨⟨t, x⟩, hx, _⟩ := hP.existsUnique g
      exact ⟨t.val, t.property, x.val, hNB x.property, hx⟩)
    have he : N = ⊥ := by simpa [htop] using hP.disjoint
    exact hN he

/-- The order and index have the same prime support in a minimally
transitive solvable interval. -/
theorem primeFactors_card_eq_index_of_minimally_transitive_solvable {G : Type}
    [Group G] [Finite G] [Group.IsSolvable G] (H : Subgroup G)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤) :
    (Nat.card G).primeFactors = H.index.primeFactors := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (ne_of_gt (Nat.card_pos (α := G))), Nat.mem_primeFactors_of_ne_zero H.index_ne_zero_of_finite]
  exact ⟨fun ⟨hp, hd⟩ => ⟨hp, prime_dvd_index_of_minimally_transitive_solvable H hmin hp hd⟩,
    fun ⟨hp, hd⟩ => ⟨hp, hd.trans H.index_dvd_card⟩⟩

/-- If the layer prime is absent from the projected index in a minimally
transitive solvable interval, it is absent from the whole projected group. -/
theorem coprime_quotient_order_of_not_dvd_projected_index {G : Type}
    [Group G] [Finite G] [Group.IsSolvable G] (H N : Subgroup G) [N.Normal]
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    {p : ℕ} (hp : p.Prime) (hnot : ¬ p ∣ (H.map (QuotientGroup.mk' N)).index) :
    p.Coprime (Nat.card (G ⧸ N)) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  exact hnot (prime_dvd_index_of_minimally_transitive_solvable (H.map (QuotientGroup.mk' N))
    (minimally_transitive_map_of_surjective H _ (QuotientGroup.mk'_surjective N) hmin) hp hd)

/-- A minimal normal layer whose prime drops out of a two-prime index leaves a
coprime prime-power projected interval, which has an exact-index comparison. -/
theorem two_prime_solvable_comparison_of_layer_prime_absent
    {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H N : Subgroup G) [N.Normal]
    (hn : N ≠ ⊥)
    (hminN : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    (htwo : H.index.primeFactors.card ≤ 2)
    {p a : ℕ} (hp : p.Prime) (hsize : Nat.card N = p ^ a)
    (hnot : ¬ p ∣ (H.map (QuotientGroup.mk' N)).index) :
    ∃ (D : Type) (_ : Group D), Nat.card D = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D) := by
  let f := QuotientGroup.mk' N
  let B := H.map f
  have ha : a ≠ 0 := by
    intro h
    exact hn (Subgroup.card_eq_one.mp (by simpa [h] using hsize))
  have hpN : p ∣ Nat.card N := hsize.symm ▸ dvd_pow_self p ha
  have hpH : p ∣ H.index :=
    prime_dvd_index_of_minimally_transitive_solvable H hmin hp (hpN.trans N.card_subgroup_dvd_card)
  have he : B.index ∣ H.index := H.index_map_dvd (QuotientGroup.mk'_surjective N)
  have hcomm : IsMulCommutative N := by
    apply Subgroup.commutator_self_eq_bot_iff.mp
    have hc := Group.IsSolvable.commutator_lt_of_ne_bot hn
    exact (hminN _ inferInstance hc.le).resolve_right (ne_of_lt hc)
  let : IsMulCommutative N := hcomm
  let : Fact p.Prime := ⟨hp⟩
  have hNp (n : N) : n ^ p = 1 := abelian_minimal_normal_pow_eq_one N hminN hpN n
  by_cases hb : B.index = 1
  · let : Fact (Nat.Prime 2) := ⟨by decide⟩
    -- At projected index one the choice of projected prime is immaterial.
    by_cases h₂ : p = 2
    · let : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact elementary_normal_layer_prime_power_quotient_total_comparison H N
        (q := 3) (a := 0) (by rw [h₂]; decide) hNp hb
    · exact elementary_normal_layer_prime_power_quotient_total_comparison H N
        (q := 2) (a := 0) (hp.coprime_iff_not_dvd.mpr (fun h => h₂ (Nat.prime_dvd_prime_iff_eq hp (by decide) |>.mp h))) hNp hb
  obtain ⟨q, hq, hqB⟩ := Nat.exists_prime_and_dvd hb
  have hpq : p ≠ q := fun h => hnot (h.symm ▸ hqB)
  have huniq {r : ℕ} (hr : r.Prime) (hrB : r ∣ B.index) : r = q := by
    by_contra hrq
    have hrp : r ≠ p := fun h => hnot (h ▸ hrB)
    have hmem {s : ℕ} (hs : s.Prime) (hd : s ∣ H.index) : s ∈ H.index.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero H.index_ne_zero_of_finite).mpr ⟨hs, hd⟩
    have hs : ({p, q, r} : Finset ℕ) ⊆ H.index.primeFactors := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact hmem hp hpH
      · exact hmem hq (hqB.trans he)
      · exact hmem hr (hrB.trans he)
    have hcard := Finset.card_le_card hs
    have hn' : ({p, q, r} : Finset ℕ).card = 3 := by
      simp [hpq, Ne.symm hrp, Ne.symm hrq]
    omega
  have hbq := Nat.eq_prime_pow_of_unique_prime_dvd B.index_ne_zero_of_finite huniq
  let : Fact q.Prime := ⟨hq⟩
  exact elementary_normal_layer_prime_power_quotient_total_comparison H N
    (hp.coprime_iff_not_dvd.mpr (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))) hNp hbq

/-- When the layer prime is shared, quotienting the layer preserves the
prime support of the interval index. -/
theorem primeFactors_projected_index_eq_of_shared_layer {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] {p a : ℕ} (hp : p.Prime)
    (hsize : Nat.card N = p ^ a) (hshared : p ∣ (H.map (QuotientGroup.mk' N)).index) :
    (H.map (QuotientGroup.mk' N)).index.primeFactors = H.index.primeFactors := by
  let B := H.map (QuotientGroup.mk' N)
  have he : H.index = H.relIndex N * B.index := index_eq_layer_relIndex_mul_projected_index H N
  ext q
  rw [Nat.mem_primeFactors_of_ne_zero B.index_ne_zero_of_finite,
    Nat.mem_primeFactors_of_ne_zero H.index_ne_zero_of_finite]
  constructor
  · intro ⟨hq, hd⟩
    exact ⟨hq, he.symm ▸ dvd_mul_of_dvd_right hd _⟩
  · intro ⟨hq, hd⟩
    rw [he] at hd
    refine ⟨hq, (hq.dvd_mul.mp hd).elim (fun h => ?_) id⟩
    have hqp : q = p :=
      Nat.prime_eq_prime_of_dvd_pow hq hp (hsize ▸ h.trans (H.relIndex_dvd_card N))
    exact hqp.symm ▸ hshared

/-- The remaining shared-layer case has two primes on both sides, and
its projected index is strictly smaller by a power of the shared prime. -/
theorem shared_layer_two_prime_index_descent {G : Type} [Group G] [Finite G]
    [Group.IsSolvable G] (H N : Subgroup G) [N.Normal]
    (hcore : H.normalCore = ⊥) (hn : N ≠ ⊥)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    (htwo : H.index.primeFactors.card ≤ 2)
    (hpow : ∀ q b : ℕ, q.Prime → H.index ≠ q ^ b)
    {p a : ℕ} (hp : p.Prime) (hsize : Nat.card N = p ^ a)
    (hshared : p ∣ (H.map (QuotientGroup.mk' N)).index) :
    let B := H.map (QuotientGroup.mk' N)
    (Nat.card G).primeFactors = (Nat.card (G ⧸ N)).primeFactors ∧
      B.index.primeFactors.card = 2 ∧ p ∣ H.relIndex N ∧ B.index < H.index := by
  let f := QuotientGroup.mk' N
  let B := H.map f
  have hf := QuotientGroup.mk'_surjective N
  have he := primeFactors_projected_index_eq_of_shared_layer H N hp hsize hshared
  have hpH : p ∣ H.index := hshared.trans (H.index_map_dvd hf)
  have hc : H.index.primeFactors.card = 2 := by
    by_contra hne
    have hcard : H.index.primeFactors.card ≤ 1 := by omega
    have huniq {q : ℕ} (hq : q.Prime) (hd : q ∣ H.index) : q = p :=
      Finset.card_le_one.mp hcard
        q ((Nat.mem_primeFactors_of_ne_zero H.index_ne_zero_of_finite).mpr ⟨hq, hd⟩)
        p ((Nat.mem_primeFactors_of_ne_zero H.index_ne_zero_of_finite).mpr ⟨hp, hpH⟩)
    exact hpow p _ hp (Nat.eq_prime_pow_of_unique_prime_dvd H.index_ne_zero_of_finite huniq)
  have heG := primeFactors_card_eq_index_of_minimally_transitive_solvable H hmin
  have heQ := primeFactors_card_eq_index_of_minimally_transitive_solvable B
    (minimally_transitive_map_of_surjective H f hf hmin)
  have hNH : ¬ N ≤ H := by
    intro h
    exact hn (le_bot_iff.mp (hcore ▸ Subgroup.normal_le_normalCore.mpr h))
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp (hsize ▸ H.relIndex_dvd_card N)
  have hb₀ : b ≠ 0 := fun h =>
    hNH (Subgroup.relIndex_eq_one.mp (by simpa [h] using hb))
  have hpR : p ∣ H.relIndex N := hb.symm ▸ dvd_pow_self p hb₀
  have hr : 1 < H.relIndex N :=
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (H.subgroupOf N).index_ne_zero_of_finite) hpR)
  have hind : H.index = H.relIndex N * B.index := index_eq_layer_relIndex_mul_projected_index H N
  exact ⟨heG.trans (heQ.trans he).symm, congrArg Finset.card he |>.trans hc, hpR,
    hind.symm ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero B.index_ne_zero_of_finite) hr⟩

/-- The two-index-prime solvable comparison reduces to core-free intervals
with a minimal normal layer whose prime occurs in the projected index. -/
theorem two_prime_solvable_comparison_of_shared_layer_comparison
    (shared : ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
      (H N : Subgroup G) [N.Normal],
      H.normalCore = ⊥ → ¬ H.Normal →
      (∀ r b : ℕ, r.Prime → H.index ≠ r ^ b) → ¬ Squarefree H.index →
      (∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤) →
      H.index.primeFactors.card ≤ 2 →
      N ≠ ⊥ → (∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) →
      ∀ p a : ℕ, p.Prime → Nat.card N = p ^ a → p ∣ (H.map (QuotientGroup.mk' N)).index →
      ∃ (D : Type) (_ : Group D), Nat.card D = H.index ∧
        Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D))
    {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (H : Subgroup G)
    (hmin : ∀ P : Subgroup G, (∀ g : G, ∃ t ∈ P, ∃ h ∈ H, t * h = g) → P = ⊤)
    (htwo : H.index.primeFactors.card ≤ 2) :
    ∃ (D : Type) (_ : Group D), Nat.card D = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup D) := by
  suffices hall : ∀ (n : ℕ) (E : Type) [Group E] [Finite E] [Group.IsSolvable E]
      (B : Subgroup E), Nat.card E = n →
      (∀ P : Subgroup E, (∀ g : E, ∃ t ∈ P, ∃ h ∈ B, t * h = g) → P = ⊤) →
      B.index.primeFactors.card ≤ 2 →
      ∃ (D : Type) (_ : Group D), Nat.card D = B.index ∧
        Nat.card {K : Subgroup E // B ≤ K} ≤ Nat.card (Subgroup D) from
    hall (Nat.card G) G H rfl hmin htwo
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ _ B hn hminB htwoB
    rcases subsingleton_or_nontrivial E with hsub | hnontriv
    · let : Subsingleton E := hsub
      exact nilpotent_comparison B
    let : Nontrivial E := hnontriv
    by_cases hnormal : B.Normal
    · let : B.Normal := hnormal
      exact normal_bottom B
    by_cases hpower : ∃ r b : ℕ, r.Prime ∧ B.index = r ^ b
    · obtain ⟨r, b, hr, h⟩ := hpower
      exact prime_power hr B h
    have hpow (r b : ℕ) (hr : r.Prime) (he : B.index = r ^ b) : False :=
      hpower ⟨r, b, hr, he⟩
    by_cases hsq : Squarefree B.index
    · exact solvable_squarefree_interval_comparison B hsq
    let C := B.normalCore
    by_cases hC : C = ⊥
    swap
    · apply lift_quotient_comparison B C B.normalCore_le
      have hlt : Nat.card (E ⧸ C) < n := by
        rw [← Subgroup.index_eq_card, ← hn, ← C.card_mul_index]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero C.index_ne_zero_of_finite)
          ((Subgroup.one_lt_card_iff_ne_bot C).mpr hC)
      let f := QuotientGroup.mk' C
      have hf := QuotientGroup.mk'_surjective C
      have hi : (B.map f).index = B.index :=
        B.index_map_eq hf ((QuotientGroup.ker_mk' C).symm ▸ B.normalCore_le)
      exact ih _ hlt (E ⧸ C) (B.map f) rfl
        (minimally_transitive_map_of_surjective B f hf hminB) (hi.symm ▸ htwoB)
    obtain ⟨N, _, hN, hminN, p, a, hp, hsize⟩ := exists_minimal_normal_prime_power E
    by_cases hshared : p ∣ (B.map (QuotientGroup.mk' N)).index
    · exact shared E B N hC hnormal hpow hsq hminB htwoB hN hminN p a hp hsize hshared
    · exact two_prime_solvable_comparison_of_layer_prime_absent B N hN hminN hminB htwoB hp hsize hshared

end LeftToSolve.MO242299
