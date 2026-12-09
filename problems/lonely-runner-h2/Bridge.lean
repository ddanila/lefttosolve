import Normalize
import Search

namespace LonelyRunnerSieve

instance (p t y : ℕ) : Decidable (Good p t y) :=
  inferInstanceAs (Decidable (p ≤ t * y % (8 * p) ∧ t * y % (8 * p) ≤ 7 * p))

def speedPool (p : ℕ) : Finset ℕ :=
  (Finset.range (8 * p)).filter fun s => 1 ≤ s % p ∧ s % p ≤ p / 2

def halfTimes (p : ℕ) : Finset ℕ := Finset.range (4 * p + 1)

def badTimes (p s : ℕ) : Finset ℕ := (halfTimes p).filter fun t => ¬Good p t s

def anchorTimes (p even odd : ℕ) : Finset ℕ :=
  (halfTimes p).filter fun t => Good p t even ∧ Good p t odd

def evenCost (s : ℕ) : ℕ := if 2 ∣ s then 1 else 0

theorem normalized_of_no_cover (p even : ℕ) (hc : Nat.Coprime 8 p)
    (helt : even < 8 * p) (he8 : 8 ∣ even) (hep : even % p = 1)
    (hno : ∀ odd ∈ speedPool p, odd % 8 = 1 →
      ∀ used : Finset ℕ, used ⊆ speedPool p → used.card ≤ 5 →
        (∑ s ∈ used, evenCost s) ≤ 4 →
        ¬Covers (badTimes p) (anchorTimes p even odd) used) :
    NormalizedCase p := by
  intro z hz hcount ⟨i, hi8, hip⟩ ⟨j, hj⟩
  have hei : z i = even := by
    have h8 : z i ≡ even [MOD 8] := by
      change z i % 8 = even % 8
      rw [Nat.mod_eq_zero_of_dvd hi8, Nat.mod_eq_zero_of_dvd he8]
    have hp : z i ≡ even [MOD p] := hip.trans hep.symm
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h8, hp⟩
    change z i % (8 * p) = even % (8 * p) at hm
    simpa only [Nat.mod_eq_of_lt (hz i).1, Nat.mod_eq_of_lt helt] using hm
  have hij : i ≠ j := by
    intro h
    have hzero := Nat.mod_eq_zero_of_dvd hi8
    rw [h, hj] at hzero
    omega
  have hpool (k) : z k ∈ speedPool p := by
    simpa only [speedPool, Finset.mem_filter, Finset.mem_range] using hz k
  let indices := (Finset.univ.erase i).erase j
  let used := indices.image z
  have hsub : used ⊆ speedPool p := by
    intro s hs
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
    exact hpool k
  have hsize : used.card ≤ 5 := by
    apply Finset.card_image_le.trans
    have hji : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
    simp [indices, Finset.card_erase_of_mem hji, Finset.card_erase_of_mem (Finset.mem_univ i)]
  have heven : (∑ s ∈ used, evenCost s) ≤ 4 := by
    simp only [evenCost, Finset.sum_boole, Nat.cast_id]
    dsimp only [used]
    rw [Finset.filter_image]
    apply Finset.card_image_le.trans
    let originalEven := Finset.univ.filter fun k => 2 ∣ z k
    have his : i ∈ originalEven :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_trans (by decide : 2 ∣ 8) hi8⟩
    have hinside : indices.filter (fun k => 2 ∣ z k) ⊆ originalEven.erase i := by
      intro k hk
      obtain ⟨hki, hke⟩ := Finset.mem_filter.mp hk
      have hki' := Finset.mem_of_mem_erase hki
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hki').1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hke⟩⟩
    apply (Finset.card_le_card hinside).trans
    rw [Finset.card_erase_of_mem his]
    exact Nat.sub_le_sub_right hcount 1
  by_contra! h
  apply hno (z j) (hpool j) hj used hsub hsize heven
  intro t ht
  obtain ⟨htt, hti, htj⟩ := Finset.mem_filter.mp ht
  obtain ⟨k, hk⟩ := h t
  have hki : k ≠ i := fun e => hk (e ▸ (hei ▸ hti))
  have hkj : k ≠ j := fun e => hk (e ▸ htj)
  have hmem : k ∈ indices := Finset.mem_erase.mpr
    ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩⟩
  exact ⟨z k, Finset.mem_image_of_mem z hmem, Finset.mem_filter.mpr ⟨htt, hk⟩⟩

theorem normalized_of_search_false (p even : ℕ) (hc : Nat.Coprime 8 p)
    (helt : even < 8 * p) (he8 : 8 ∣ even) (hep : even % p = 1)
    (choices : List ℕ) (hchoices : ∀ s ∈ speedPool p, s ∈ choices)
    (bound : Finset ℕ → ℕ → ℕ → ℕ)
    (pivot : (left : Finset ℕ) → left.Nonempty → {t // t ∈ left})
    (hbound : BoundsGains (badTimes p) evenCost choices bound)
    (hfalse : ∀ odd ∈ speedPool p, odd % 8 = 1 →
      coverSearch (badTimes p) evenCost choices bound pivot
        5 4 (anchorTimes p even odd) = false) :
    NormalizedCase p := by
  apply normalized_of_no_cover p even hc helt he8 hep
  intro odd hodd hmod used hsub hcard hcost hcover
  have htrue := coverSearch_complete (badTimes p) evenCost choices
    bound pivot hbound 5 4 (anchorTimes p even odd) used
    (fun s hs => hchoices s (hsub hs)) hcard hcost hcover
  rw [hfalse odd hodd hmod] at htrue
  contradiction

def speedList (p : ℕ) : List ℕ :=
  (List.range (8 * p)).filter fun s => decide (1 ≤ s % p ∧ s % p ≤ p / 2)

theorem mem_speedList (p s : ℕ) : s ∈ speedList p ↔ s ∈ speedPool p := by
  simp [speedList, speedPool]

private def prices (p : ℕ) (left : Finset ℕ) (fuel budget : ℕ) : ℕ × ℕ :=
  let gains := (speedList p).map fun s => (evenCost s, gain (badTimes p) left s)
  let odds := (gains.filter fun g => g.1 == 0).map Prod.snd
  let evens := ((gains.filter fun g => g.1 == 1).map Prod.snd).mergeSort (· ≥ ·)
  let best := (odds ++ evens.take budget).mergeSort (· ≥ ·)
  let base := best[fuel]?.getD 0
  (base, evens[budget]?.getD 0 - base)

def sieveBound (p : ℕ) : Finset ℕ → ℕ → ℕ → ℕ :=
  priceBound (badTimes p) evenCost (speedPool p)
    (fun left fuel budget => (prices p left fuel budget).1)
    (fun left fuel budget => (prices p left fuel budget).2)

theorem sieveBound_valid (p : ℕ) :
    BoundsGains (badTimes p) evenCost (speedList p) (sieveBound p) := by
  intro left fuel budget used hchoices
  apply priceBound_valid
  intro s hs
  exact Finset.mem_toList.mpr ((mem_speedList p s).mp (hchoices s hs))

def sieveSearch (p even odd : ℕ) : Bool :=
  coverSearch (badTimes p) evenCost (speedList p) (sieveBound p)
    (fun left h => ⟨left.min' h, left.min'_mem h⟩) 5 4 (anchorTimes p even odd)

theorem normalized_of_sieve_false (p even : ℕ) (hc : Nat.Coprime 8 p)
    (helt : even < 8 * p) (he8 : 8 ∣ even) (hep : even % p = 1)
    (hfalse : ∀ odd ∈ speedPool p, odd % 8 = 1 → sieveSearch p even odd = false) :
    NormalizedCase p :=
  normalized_of_search_false p even hc helt he8 hep (speedList p)
    (fun s => (mem_speedList p s).mpr) (sieveBound p) _ (sieveBound_valid p) hfalse

end LonelyRunnerSieve
