import Bridge
import MaskSearch

namespace LonelyRunnerSieve

def sieveBytes (p : ℕ) : ℕ := (4 * p + 8) / 8

private theorem halfTimes_fit (p : ℕ) : 4 * p + 1 ≤ 8 * sieveBytes p := by
  unfold sieveBytes
  omega

def badMask (p s : ℕ) : ℕ :=
  maskOf (fun t => decide (t < 4 * p + 1 ∧ ¬Good p t s)) (4 * p + 1)

def anchorMask (p even odd : ℕ) : ℕ :=
  maskOf (fun t => decide (t < 4 * p + 1 ∧ Good p t even ∧ Good p t odd)) (4 * p + 1)

theorem badMask_set (p s : ℕ) : maskSet (8 * sieveBytes p) (badMask p s) = badTimes p s := by
  ext t
  simp only [mem_maskSet, badMask, testBit_maskOf, Bool.and_eq_true_iff, decide_eq_true_eq,
    badTimes, halfTimes, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    exact h.2.2
  · intro h
    exact ⟨h.1.trans_le (halfTimes_fit p), h.1, h⟩

theorem anchorMask_set (p even odd : ℕ) :
    maskSet (8 * sieveBytes p) (anchorMask p even odd) = anchorTimes p even odd := by
  ext t
  simp only [mem_maskSet, anchorMask, testBit_maskOf, Bool.and_eq_true_iff, decide_eq_true_eq,
    anchorTimes, halfTimes, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    exact h.2.2
  · intro h
    exact ⟨h.1.trans_le (halfTimes_fit p), h.1, h⟩

def maskTable (p : ℕ) : Array ℕ :=
  Array.ofFn (fun s : Fin (8 * p) => badMask p s)

def tableMask (p s : ℕ) : ℕ := ((maskTable p)[s]?).getD 0

theorem tableMask_eq (p s : ℕ) (hs : s ∈ speedPool p) :
    tableMask p s = badMask p s := by
  have hlt : s < 8 * p := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
  simp [tableMask, maskTable, hlt]

private def pickPrices (gains : List (ℕ × ℕ)) (fuel budget : ℕ) : ℕ × ℕ :=
  let odds := (gains.filter fun g => g.1 == 0).map Prod.snd
  let evens := ((gains.filter fun g => g.1 == 1).map Prod.snd).mergeSort (· ≥ ·)
  let best := (odds ++ evens.take budget).mergeSort (· ≥ ·)
  let base := best[fuel]?.getD 0
  (base, evens[budget]?.getD 0 - base)

def maskBound (bytes : ℕ) (choices : List ℕ) (bad : ℕ → ℕ)
    (left fuel budget : ℕ) : ℕ :=
  let gains := choices.map fun s => (evenCost s, countBytes (left &&& bad s) bytes)
  let (a, b) := pickPrices gains fuel budget
  a * fuel + b * budget + (gains.map fun (c, g) => g - (a + b * c)).sum

theorem maskBound_valid (bytes : ℕ) (choices : List ℕ) (hd : choices.Nodup)
    (bad : ℕ → ℕ) (left fuel budget : ℕ) (used : Finset ℕ)
    (hchoices : ∀ s ∈ used, s ∈ choices) (hfuel : used.card ≤ fuel)
    (hbudget : (∑ s ∈ used, evenCost s) ≤ budget) :
    (∑ s ∈ used, countBytes (left &&& bad s) bytes) ≤
      maskBound bytes choices bad left fuel budget := by
  let gains := choices.map fun s => (evenCost s, countBytes (left &&& bad s) bytes)
  let a := (pickPrices gains fuel budget).1
  let b := (pickPrices gains fuel budget).2
  let decode := maskSet (8 * bytes)
  have heq (s : ℕ) :
      gain (decode ∘ bad) (decode left) s = countBytes (left &&& bad s) bytes := by
    rw [countBytes_eq_card, maskSet_and]
    rfl
  have hb := priceBound_valid (decode ∘ bad) evenCost choices.toFinset
    (fun _ _ _ => a) (fun _ _ _ => b) (decode left) fuel budget used
    (fun s hs => Finset.mem_toList.mpr (List.mem_toFinset.mpr (hchoices s hs))) hfuel hbudget
  simp only [priceBound, heq, List.sum_toFinset _ hd] at hb
  simpa only [maskBound, List.map_map, Function.comp_def, gains, a, b] using hb

private def timeOrder (p : ℕ) (bad : ℕ → ℕ) : List ℕ :=
  let choices := speedList p
  let ranks := (List.range (4 * p + 1)).map fun t =>
    (t, (choices.filter fun s => (bad s).testBit t).length)
  (ranks.mergeSort fun a b => a.2 ≤ b.2).map Prod.fst

def fastSieve (p even odd : ℕ) : Bool :=
  let bytes := sieveBytes p
  let choices := speedList p
  let bad := tableMask p
  maskCoverSearch bytes bad evenCost choices (timeOrder p bad)
    (maskBound bytes choices bad) 5 4 (anchorMask p even odd)

theorem normalized_of_fastSieve_false (p even : ℕ) (hc : Nat.Coprime 8 p)
    (helt : even < 8 * p) (he8 : 8 ∣ even) (hep : even % p = 1)
    (hfalse : ∀ odd ∈ speedPool p, odd % 8 = 1 → fastSieve p even odd = false) :
    NormalizedCase p := by
  apply normalized_of_no_cover p even hc helt he8 hep
  intro odd hodd hmod used hsub hcard hcost hcover
  have hd : (speedList p).Nodup := List.Nodup.filter _ List.nodup_range
  have hc' : Covers (fun s => maskSet (8 * sieveBytes p) (tableMask p s))
      (maskSet (8 * sieveBytes p) (anchorMask p even odd)) used := by
    rw [anchorMask_set]
    intro t ht
    obtain ⟨s, hs, hbad⟩ := hcover t ht
    exact ⟨s, hs, by simpa [tableMask_eq p s (hsub hs), badMask_set] using hbad⟩
  have htrue : fastSieve p even odd = true :=
    maskCoverSearch_complete _ _ _ _ _ _ (maskBound_valid _ _ hd _) 5 4 _ used
      (fun s hs => (mem_speedList p s).mpr (hsub hs)) hcard hcost hc'
  rw [hfalse odd hodd hmod] at htrue
  contradiction

end LonelyRunnerSieve
