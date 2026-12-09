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

structure SieveGains where
  table : Array ℕ
  entries : List (ℕ × ℕ)
  oddTop : List ℕ
  evenTop : List ℕ
  deriving DecidableEq

def getSieveGain (state : SieveGains) (s : ℕ) : ℕ := state.table[s]?.getD 0

private def insertTop : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _ + 1, gain, [] => [gain]
  | cap + 1, gain, g :: gs =>
    if g ≤ gain then gain :: (g :: gs).take cap else g :: insertTop cap gain gs

def prepareSieveGains (p : ℕ) (choices : List ℕ) (bad : ℕ → ℕ) (left : ℕ) : SieveGains :=
  let table := Array.ofFn (fun s : Fin (8 * p) => countBytes (left &&& bad s) (sieveBytes p))
  let entries := choices.map fun s => (evenCost s, table[s]?.getD 0)
  let tops := entries.foldl (fun (odds, evens) (c, g) =>
    if c = 0 then (insertTop 6 g odds, evens) else (odds, insertTop 6 g evens)) ([], [])
  ⟨table, entries, tops.1, tops.2⟩

theorem getSieveGain_prepare (p : ℕ) (choices : List ℕ) (bad : ℕ → ℕ)
    (left s : ℕ) (hs : s ∈ speedPool p) :
    getSieveGain (prepareSieveGains p choices bad left) s =
      countBytes (left &&& bad s) (sieveBytes p) := by
  have hlt : s < 8 * p := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
  simp [getSieveGain, prepareSieveGains, hlt]

private def pickPrices (state : SieveGains) (fuel budget : ℕ) : ℕ × ℕ :=
  let best := (state.oddTop ++ state.evenTop.take budget).mergeSort (· ≥ ·)
  let base := best[fuel]?.getD 0
  (base, state.evenTop[budget]?.getD 0 - base)

def maskBound (state : SieveGains) (fuel budget : ℕ) : ℕ :=
  let (a, b) := pickPrices state fuel budget
  a * fuel + b * budget + (state.entries.map fun (c, g) => g - (a + b * c)).sum

theorem maskBound_valid (p : ℕ) (bad : ℕ → ℕ)
    (left fuel budget : ℕ) (used : Finset ℕ)
    (hchoices : ∀ s ∈ used, s ∈ speedList p) (hfuel : used.card ≤ fuel)
    (hbudget : (∑ s ∈ used, evenCost s) ≤ budget) :
    (∑ s ∈ used, countBytes (left &&& bad s) (sieveBytes p)) ≤
      maskBound (prepareSieveGains p (speedList p) bad left) fuel budget := by
  let state := prepareSieveGains p (speedList p) bad left
  let a := (pickPrices state fuel budget).1
  let b := (pickPrices state fuel budget).2
  let decode := maskSet (8 * sieveBytes p)
  have heq (s : ℕ) :
      gain (decode ∘ bad) (decode left) s = countBytes (left &&& bad s) (sieveBytes p) := by
    rw [countBytes_eq_card, maskSet_and]
    rfl
  have hd : (speedList p).Nodup := List.Nodup.filter _ List.nodup_range
  have hb := priceBound_valid (decode ∘ bad) evenCost (speedList p).toFinset
    (fun _ _ _ => a) (fun _ _ _ => b) (decode left) fuel budget used
    (fun s hs => Finset.mem_toList.mpr (List.mem_toFinset.mpr (hchoices s hs))) hfuel hbudget
  simp only [priceBound, heq, List.sum_toFinset _ hd] at hb
  change _ ≤ a * fuel + b * budget + (state.entries.map _).sum
  convert hb using 2
  apply congrArg List.sum
  change List.map _ (List.map _ (speedList p)) = _
  rw [List.map_map]
  apply List.map_congr_left
  intro s hs
  change getSieveGain state s - _ = _
  rw [getSieveGain_prepare p _ _ _ _ ((mem_speedList p s).mp hs)]
  rfl

def timeOrder (p : ℕ) (bad : ℕ → ℕ) : List ℕ :=
  let choices := speedList p
  let ranks := (List.range (4 * p + 1)).map fun t =>
    (t, (choices.filter fun s => (bad s).testBit t).length)
  (ranks.mergeSort fun a b => a.2 ≤ b.2).map Prod.fst

def fastSieveAt (p fuel budget left : ℕ) : Bool :=
  let bytes := sieveBytes p
  let choices := speedList p
  let table := maskTable p
  let bad := fun s => table[s]?.getD 0
  maskCoverSearch bytes bad evenCost choices (timeOrder p bad)
    (prepareSieveGains p choices bad) getSieveGain maskBound fuel budget left

def fastSieveStep (p fuel budget left : ℕ) : MaskStep :=
  let bytes := sieveBytes p
  let choices := speedList p
  let table := maskTable p
  let bad := fun s => table[s]?.getD 0
  maskCoverStep bytes bad evenCost choices (timeOrder p bad)
    (prepareSieveGains p choices bad) getSieveGain maskBound fuel budget left

theorem fastSieveAt_succ (p fuel budget left : ℕ) :
    fastSieveAt p (fuel + 1) budget left =
      match fastSieveStep p fuel budget left with
      | .done result => result
      | .branches children => children.any fun (remaining, next) =>
        fastSieveAt p fuel remaining next := by
  unfold fastSieveAt fastSieveStep
  rw [maskCoverSearch]
  rfl

theorem fastSieveAt_false_of_branches (p fuel budget left : ℕ)
    (children : List (ℕ × ℕ)) (hstep : fastSieveStep p fuel budget left = .branches children)
    (hchildren : ∀ child ∈ children, fastSieveAt p fuel child.1 child.2 = false) :
    fastSieveAt p (fuel + 1) budget left = false := by
  rw [fastSieveAt_succ, hstep]
  apply List.any_eq_false.mpr
  rintro ⟨remaining, next⟩ hmem
  simp [hchildren (remaining, next) hmem]

def fastSieve (p even odd : ℕ) : Bool := fastSieveAt p 5 4 (anchorMask p even odd)

theorem normalized_of_masks_no_cover (p even : ℕ) (hc : Nat.Coprime 8 p)
    (helt : even < 8 * p) (he8 : 8 ∣ even) (hep : even % p = 1)
    (hno : ∀ odd ∈ speedPool p, odd % 8 = 1 →
      ¬MaskCoverPossible (sieveBytes p) (tableMask p) evenCost (speedList p)
        5 4 (anchorMask p even odd)) :
    NormalizedCase p := by
  apply normalized_of_no_cover p even hc helt he8 hep
  intro odd hodd hmod used hsub hcard hcost hcover
  apply hno odd hodd hmod
  refine ⟨used, fun s hs => (mem_speedList p s).mpr (hsub hs), hcard, hcost, ?_⟩
  rw [anchorMask_set]
  intro t ht
  obtain ⟨s, hs, hbad⟩ := hcover t ht
  exact ⟨s, hs, by simpa [tableMask_eq p s (hsub hs), badMask_set] using hbad⟩

theorem normalized_of_fastSieve_false (p even : ℕ) (hc : Nat.Coprime 8 p)
    (helt : even < 8 * p) (he8 : 8 ∣ even) (hep : even % p = 1)
    (hfalse : ∀ odd ∈ speedPool p, odd % 8 = 1 → fastSieve p even odd = false) :
    NormalizedCase p := by
  apply normalized_of_masks_no_cover p even hc helt he8 hep
  intro odd hodd hmod
  rintro ⟨used, hchoices, hcard, hcost, hcover⟩
  have htrue : fastSieve p even odd = true := by
    unfold fastSieve fastSieveAt
    exact maskCoverSearch_complete (sieveBytes p) (tableMask p) evenCost
      (speedList p) (timeOrder p (tableMask p))
      (prepareSieveGains p (speedList p) (tableMask p)) getSieveGain maskBound
      (fun left s hs => getSieveGain_prepare p (speedList p) (tableMask p) left s
        ((mem_speedList p s).mp hs))
      (maskBound_valid p (tableMask p)) 5 4 (anchorMask p even odd) used
      hchoices hcard hcost hcover
  rw [hfalse odd hodd hmod] at htrue
  contradiction

def FastCase (p even : ℕ) : Prop :=
  (speedList p).all (fun odd => decide (odd % 8 ≠ 1) || !fastSieve p even odd) = true

theorem normalized_of_fastCase (p even : ℕ) (hc : Nat.Coprime 8 p)
    (helt : even < 8 * p) (he8 : 8 ∣ even) (hep : even % p = 1)
    (hcase : FastCase p even) : NormalizedCase p := by
  apply normalized_of_fastSieve_false p even hc helt he8 hep
  intro odd hodd hmod
  have h := List.all_eq_true.mp hcase odd ((mem_speedList p odd).mpr hodd)
  simpa [hmod] using h

end LonelyRunnerSieve
