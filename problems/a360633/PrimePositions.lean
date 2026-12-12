import OMAReductions.R_oeis_a360633_R1
import OMAReductions.R_oeis_a360633_R2

/-! A sufficient prime distribution condition for the greedy multiplication table.
The definitions and private lemmas about mex below are adapted from @pankovpv,
oeis-a360633.R1. The prime barrier and injectivity come from R2. -/

namespace A360633
open OMA.S_oeis_a360633 OMA.R_oeis_a360633_R1

/-- Each composite m has a prime in (m, 2m) at each index parity.
Indices here are zero-based, so position i means term i+1. -/
def PrimePositions : Prop :=
  ∀ m : ℕ, 1 < m → ¬ m.Prime → ∀ r : ℕ, r < 2 →
    ∃ i : ℕ, i % 2 = r ∧ (a360613 (i+1)).Prime ∧
      m < a360613 (i+1) ∧ a360613 (i+1) < 2*m

/-- `m` appears as a product `l[i] * l[j]` with `i` even and `j` odd in `prefixList t`. -/
def InProd (t m : ℕ) : Prop :=
  ∃ i j : ℕ, i < t ∧ j < t ∧ i % 2 = 0 ∧ j % 2 = 1 ∧
    (prefixList t).getD i 0 * (prefixList t).getD j 0 = m

/-- The least positive integer missing from the product table of `prefixList t`. -/
noncomputable def mex (t : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ¬ InProd t m}

private lemma mex_set_nonempty (t : ℕ) : {m : ℕ | 0 < m ∧ ¬ InProd t m}.Nonempty := by
  let M := (prefixList t).foldr max 0
  refine ⟨M * M + 1, Nat.succ_pos _, ?_⟩
  rintro ⟨i, j, _, _, _, _, heq⟩
  have h1 : (prefixList t).getD i 0 ≤ M := getD_le_foldr_max (prefixList t) i
  have h2 : (prefixList t).getD j 0 ≤ M := getD_le_foldr_max (prefixList t) j
  have hmul : (prefixList t).getD i 0 * (prefixList t).getD j 0 ≤ M * M :=
    Nat.mul_le_mul h1 h2
  omega

private lemma mex_pos (t : ℕ) : 0 < mex t :=
  (Nat.sInf_mem (mex_set_nonempty t)).1

private lemma mex_not_inProd (t : ℕ) : ¬ InProd t (mex t) :=
  (Nat.sInf_mem (mex_set_nonempty t)).2

private lemma lt_mex_inProd {t k : ℕ} (hk0 : 0 < k) (hkm : k < mex t) : InProd t k := by
  by_contra hnot
  have hle : mex t ≤ k := Nat.sInf_le ⟨hk0, hnot⟩
  omega

private lemma mex_mem_U_or_V {s : ℕ} (hs : 2 ≤ s) {U V : Set ℕ}
    (hUpos : ∀ u ∈ U, 0 < u) (hVpos : ∀ v ∈ V, 0 < v)
    (hO : ∀ i : ℕ, i < s → i % 2 = 0 → (prefixList s).getD i 0 ∈ U)
    (hE : ∀ j : ℕ, j < s → j % 2 = 1 → (prefixList s).getD j 0 ∈ V)
    (huniq : ∀ m : ℕ, 0 < m → ∃! p : ℕ × ℕ, p.1 ∈ U ∧ p.2 ∈ V ∧ p.1 * p.2 = m) :
    mex s ∈ U ∨ mex s ∈ V := by
  have h1U : 1 ∈ U := by
    rw [← prefixList_getD_zero hs]
    exact hO 0 (by omega) (by omega)
  have h1V : 1 ∈ V := by
    rw [← prefixList_getD_one hs]
    exact hE 1 (by omega) (by omega)
  obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, _⟩ := huniq (mex s) (mex_pos s)
  dsimp at hu hv huv
  have hu0 : 0 < u := hUpos u hu
  have hv0 : 0 < v := hVpos v hv
  by_cases hu1 : u = 1
  · right
    rw [hu1, Nat.one_mul] at huv
    rwa [← huv]
  · by_cases hv1 : v = 1
    · left
      rw [hv1, Nat.mul_one] at huv
      rwa [← huv]
    · exfalso
      have hu2 : 2 ≤ u := by omega
      have hv2 : 2 ≤ v := by omega
      have hult : u < mex s := by nlinarith
      have hvlt : v < mex s := by nlinarith
      obtain ⟨i, j, hi, hj, hei, hoj, hij⟩ := lt_mex_inProd hu0 hult
      have huniq_u : ((prefixList s).getD i 0, (prefixList s).getD j 0) = (u, 1) :=
        (huniq u hu0).unique ⟨hO i hi hei, hE j hj hoj, hij⟩ ⟨hu, h1V, Nat.mul_one u⟩
      have hui : (prefixList s).getD i 0 = u := congrArg Prod.fst huniq_u
      obtain ⟨i', j', hi', hj', hei', hoj', hij'⟩ := lt_mex_inProd hv0 hvlt
      have huniq_v : ((prefixList s).getD i' 0, (prefixList s).getD j' 0) = (1, v) :=
        (huniq v hv0).unique ⟨hO i' hi' hei', hE j' hj' hoj', hij'⟩ ⟨h1U, hv, Nat.one_mul v⟩
      have hvj' : (prefixList s).getD j' 0 = v := congrArg Prod.snd huniq_v
      exact mex_not_inProd s ⟨i, j', hi, hj', hei, hoj', by rw [hui, hvj', huv]⟩

private theorem before {t i : ℕ} (ht : 2 ≤ t) (hp : (a360613 (i+1)).Prime)
    (hlt : a360613 (i+1) < a360613 (t+1)) : 2 ≤ i ∧ i < t := by
  have hi : 2 ≤ i := by
    have := hp.two_le
    by_contra! h
    interval_cases i <;> norm_num [OMA.R_oeis_a360633_R2.term_zero,
      OMA.R_oeis_a360633_R2.term_one] at this
  obtain ⟨j, _, hj, prev⟩ := OMA.R_oeis_a360633_R2.prime_barrier hp
  have hj0 : 0 < j := by
    by_contra! h
    have : j = 0 := by omega
    subst j
    rw [OMA.R_oeis_a360633_R2.term_zero] at hj
    have := hp.two_le
    omega
  have := OMA.R_oeis_a360633_R2.term_inj hj0 (by omega : 0 < i) hj
  subst j
  exact ⟨hi, lt_of_not_ge fun h => by
    rcases h.eq_or_lt with he|hl
    · subst t; omega
    · have := prev t hl; omega⟩

/-- `prefixList t` extends to a complete unique multiplicative decomposition of the positive integers. -/
def Extendable (t : ℕ) : Prop :=
  ∃ U V : Set ℕ,
    (∀ u ∈ U, 0 < u) ∧
    (∀ v ∈ V, 0 < v) ∧
    (∀ i : ℕ, i < t → i % 2 = 0 → (prefixList t).getD i 0 ∈ U) ∧
    (∀ j : ℕ, j < t → j % 2 = 1 → (prefixList t).getD j 0 ∈ V) ∧
    (∀ m : ℕ, 0 < m → ∃! p : ℕ × ℕ, p.1 ∈ U ∧ p.2 ∈ V ∧ p.1 * p.2 = m)


private theorem missing {t : ℕ} (ht : 2 ≤ t) (i : ℕ) (hi : i < t) :
    (prefixList t).getD i 0 ≠ mex t := by
  intro he
  apply mex_not_inProd t
  by_cases h : i % 2 = 0
  · exact ⟨i,1,hi,by omega,h,by decide,by rw [prefixList_getD_one ht, mul_one,he]⟩
  · exact ⟨0,i,by omega,hi,by decide,by omega,by rw [prefixList_getD_zero ht,one_mul,he]⟩

/-- On one whole axis even the next candidate, if it is that axis's turn,
is bounded by the current least missing product. -/
theorem shortAxis {t : ℕ} (ht : 2 ≤ t) (ext : Extendable t) :
    ∃ r : ℕ, r < 2 ∧ ∀ i : ℕ, 2 ≤ i → i ≤ t → i % 2 = r →
      a360613 (i+1) ≤ mex t := by
  obtain ⟨U,V,up,vp,hu,hv,uniq⟩ := ext
  have hm := mex_pos t
  have absent := missing ht
  rcases mex_mem_U_or_V ht up vp hu hv uniq with h|h
  · refine ⟨0, by decide, ?_⟩
    intro i hi2 hit par
    apply a360613_succ_le _ _ hm
    rw [good_append_even_iff hi2 par hm]
    intro a b c ha hb hc ea eb ec eq
    rw [← prefixList_getD_mono ha hit, ← prefixList_getD_mono hb hit,
        ← prefixList_getD_mono hc hit] at eq
    have hvb := hv b (by omega) eb
    have pair : (mex t, (prefixList t).getD b 0) =
        ((prefixList t).getD a 0, (prefixList t).getD c 0) :=
      (uniq _ (Nat.mul_pos hm (vp _ hvb))).unique
        ⟨h,hvb,rfl⟩ ⟨hu a (by omega) ea,hv c (by omega) ec,eq.symm⟩
    exact absent a (by omega) (congrArg Prod.fst pair.symm)
  · refine ⟨1, by decide, ?_⟩
    intro i hi2 hit par
    apply a360613_succ_le _ _ hm
    rw [good_append_odd_iff hi2 par hm]
    intro a b c ha hb hc ea eb ec eq
    rw [← prefixList_getD_mono ha hit, ← prefixList_getD_mono hb hit,
        ← prefixList_getD_mono hc hit] at eq
    have hua := hu a (by omega) ea
    have pair : ((prefixList t).getD a 0, mex t) =
        ((prefixList t).getD b 0, (prefixList t).getD c 0) :=
      (uniq _ (Nat.mul_pos (up _ hua) hm)).unique
        ⟨hua,h,rfl⟩ ⟨hu b (by omega) eb,hv c (by omega) ec,eq.symm⟩
    exact absent c (by omega) (congrArg Prod.snd pair.symm)

/-- Even a single overshoot forces a composite gap. Every prime strictly
between the least missing product and the next term occurs on the same axis. -/
theorem gap {t : ℕ} (ht : 2 ≤ t) (ext : Extendable t)
    (bad : mex t < a360613 (t+1)) :
    1 < mex t ∧ ¬ (mex t).Prime ∧
    ∀ i : ℕ, (a360613 (i+1)).Prime → mex t < a360613 (i+1) →
      a360613 (i+1) < a360613 (t+1) → i % 2 = t % 2 := by
  have hm := mex_pos t
  have absent := missing ht
  have hm1 : 1 < mex t := by
    have h := absent 0 (by omega)
    rw [prefixList_getD_zero ht] at h
    omega
  have comp : ¬ (mex t).Prime := by
    intro hp
    obtain ⟨i,_,he,_⟩ := OMA.R_oeis_a360633_R2.prime_barrier hp
    have hi := (before (i:=i) ht (he.symm ▸ hp) (by omega)).2
    exact absent i hi ((prefixList_getD_eq_a360613 hi).trans he)
  refine ⟨hm1,comp,?_⟩
  intro i hp lo hi
  obtain ⟨hi2,hit⟩ := before ht hp hi
  obtain ⟨r,hr,small⟩ := shortAxis ht ext
  have ht' : t % 2 ≠ r := fun eq => bad.not_ge (small t ht le_rfl eq)
  have hi' : i % 2 ≠ r := fun eq => lo.not_ge (small i hi2 hit.le eq)
  omega

theorem growth (dist : PrimePositions) : H2 := by
  intro t ht ext
  change a360613 (t+1) < 2 * mex t
  by_contra! bad
  have hm := mex_pos t
  obtain ⟨h,comp,par⟩ := gap ht ext (by omega)
  obtain ⟨i,hi,hp,lo,up⟩ := dist _ h comp (1 - t%2) (by omega)
  have := par i hp lo (by omega)
  omega

theorem conditional (extend : H1) (dist : PrimePositions) :
    ∀ m : ℕ, 0 < m → ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ A n k = m :=
  OMA.R_oeis_a360633_R1.main extend (growth dist)

#print axioms gap
#print axioms conditional
end A360633
