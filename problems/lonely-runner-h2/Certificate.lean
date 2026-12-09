import Mask
import Search

namespace LonelyRunnerSieve

def MaskCoverPossible (bytes : ℕ) (bad cost : ℕ → ℕ) (choices : List ℕ)
    (fuel budget left : ℕ) : Prop :=
  ∃ used : Finset ℕ, (∀ s ∈ used, s ∈ choices) ∧ used.card ≤ fuel ∧
    (∑ s ∈ used, cost s) ≤ budget ∧
    Covers (fun s => maskSet (8 * bytes) (bad s)) (maskSet (8 * bytes) left) used

def eligibleSpeeds (bytes : ℕ) (bad cost : ℕ → ℕ) (choices : List ℕ)
    (allowance : ℕ → ℕ) (budget left pivot : ℕ) : List ℕ :=
  choices.filter fun s => decide (cost s ≤ budget) && (bad s).testBit pivot &&
    decide (countBytes left bytes ≤ countBytes (left &&& bad s) bytes + allowance (cost s))

theorem maskCover_split (bytes : ℕ) (bad cost : ℕ → ℕ) (choices : List ℕ)
    (allowance : ℕ → ℕ) (fuel budget left pivot : ℕ)
    (hpivot : pivot ∈ maskSet (8 * bytes) left)
    (hbound : ∀ price (used : Finset ℕ), (∀ s ∈ used, s ∈ choices) → used.card ≤ fuel →
      (∑ s ∈ used, cost s) ≤ budget - price →
      (∑ s ∈ used, countBytes (left &&& bad s) bytes) ≤ allowance price)
    (hcover : MaskCoverPossible bytes bad cost choices (fuel + 1) budget left) :
    ∃ s ∈ eligibleSpeeds bytes bad cost choices allowance budget left pivot,
      MaskCoverPossible bytes bad cost choices fuel (budget - cost s) (maskDiff left (bad s)) := by
  obtain ⟨used, hchoices, hfuel, hbudget, hcovers⟩ := hcover
  obtain ⟨s, hs, hp⟩ := hcovers pivot hpivot
  have hc : cost s + ∑ r ∈ used.erase s, cost r = ∑ r ∈ used, cost r := by
    rw [← Finset.sum_insert (Finset.notMem_erase s used), Finset.insert_erase hs]
  have hcard := Finset.card_erase_add_one hs
  have hrem : (used.erase s).card ≤ fuel := by omega
  have hmoney : (∑ r ∈ used.erase s, cost r) ≤ budget - cost s := by omega
  have hchoice (r) (hr : r ∈ used.erase s) : r ∈ choices :=
    hchoices r (Finset.mem_of_mem_erase hr)
  have heq (r) :
      gain (fun s => maskSet (8 * bytes) (bad s)) (maskSet (8 * bytes) left) r =
        countBytes (left &&& bad r) bytes := by
    rw [countBytes_eq_card, maskSet_and]
    rfl
  have hcover := hcovers.card_le_sum_gain
  simp only [← countBytes_eq_card, heq] at hcover
  have hsum : countBytes (left &&& bad s) bytes +
      (∑ r ∈ used.erase s, countBytes (left &&& bad r) bytes) =
        ∑ r ∈ used, countBytes (left &&& bad r) bytes := by
    rw [← Finset.sum_insert (f := fun r => countBytes (left &&& bad r) bytes)
      (Finset.notMem_erase s used), Finset.insert_erase hs]
  have hkeep := hbound (cost s) (used.erase s) hchoice hrem hmoney
  refine ⟨s, ?_, used.erase s, hchoice, hrem, hmoney, ?_⟩
  · have hbit := ((mem_maskSet _ _ _).mp hp).2
    have hcost : cost s ≤ budget := by omega
    have hlarge : countBytes left bytes ≤ countBytes (left &&& bad s) bytes + allowance (cost s) := by
      omega
    simp [eligibleSpeeds, hchoices s hs, hbit, hcost, hlarge]
  · rw [maskSet_diff]
    intro t ht
    obtain ⟨hl, hn⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨r, hr, hbad⟩ := hcovers t hl
    exact ⟨r, Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ hbad), hr⟩, hbad⟩

def maskPriceBound (bytes : ℕ) (bad cost : ℕ → ℕ) (choices : List ℕ)
    (left fuel budget a b : ℕ) : ℕ :=
  a * fuel + b * budget +
    (choices.map fun s => countBytes (left &&& bad s) bytes - (a + b * cost s)).sum

theorem maskPriceBound_valid (bytes : ℕ) (bad cost : ℕ → ℕ) (choices : List ℕ)
    (hd : choices.Nodup) (left fuel budget a b : ℕ) (used : Finset ℕ)
    (hchoices : ∀ s ∈ used, s ∈ choices) (hfuel : used.card ≤ fuel)
    (hbudget : (∑ s ∈ used, cost s) ≤ budget) :
    (∑ s ∈ used, countBytes (left &&& bad s) bytes) ≤
      maskPriceBound bytes bad cost choices left fuel budget a b := by
  let decode := maskSet (8 * bytes)
  have heq (s : ℕ) :
      gain (decode ∘ bad) (decode left) s = countBytes (left &&& bad s) bytes := by
    rw [countBytes_eq_card, maskSet_and]
    rfl
  have hb := priceBound_valid (decode ∘ bad) cost choices.toFinset
    (fun _ _ _ => a) (fun _ _ _ => b) (decode left) fuel budget used
    (fun s hs => Finset.mem_toList.mpr (List.mem_toFinset.mpr (hchoices s hs))) hfuel hbudget
  simpa only [priceBound, heq, List.sum_toFinset _ hd, maskPriceBound] using hb

theorem maskCover_prune (bytes : ℕ) (bad cost : ℕ → ℕ) (choices : List ℕ)
    (hd : choices.Nodup) (fuel budget left a b : ℕ)
    (hlt : maskPriceBound bytes bad cost choices left fuel budget a b < countBytes left bytes) :
    ¬MaskCoverPossible bytes bad cost choices fuel budget left := by
  rintro ⟨used, hchoices, hfuel, hbudget, hcovers⟩
  have heq (s : ℕ) :
      gain (fun r => maskSet (8 * bytes) (bad r)) (maskSet (8 * bytes) left) s =
        countBytes (left &&& bad s) bytes := by
    rw [countBytes_eq_card, maskSet_and]
    rfl
  have hcard := hcovers.card_le_sum_gain
  simp only [← countBytes_eq_card, heq] at hcard
  exact (not_lt.mpr (hcard.trans
    (maskPriceBound_valid bytes bad cost choices hd left fuel budget a b
      used hchoices hfuel hbudget))) hlt

inductive MaskRejection where
  | prune (price surcharge : ℕ)
  | split (pivot : ℕ) (free paid : ℕ × ℕ) (children : List (ℕ × MaskRejection))

def splitAllowance (bytes : ℕ) (bad cost : ℕ → ℕ) (choices : List ℕ)
    (fuel budget left : ℕ) (free paid : ℕ × ℕ) (price : ℕ) : ℕ :=
  let (a, b) := if price = 0 then free else paid
  maskPriceBound bytes bad cost choices left fuel (budget - price) a b

theorem maskCover_exclude_children (bytes : ℕ) (bad cost : ℕ → ℕ) (choices : List ℕ)
    (hd : choices.Nodup) (fuel budget left pivot : ℕ) (free paid : ℕ × ℕ)
    (hpivot : pivot ∈ maskSet (8 * bytes) left) (speeds : List ℕ)
    (hspeeds : eligibleSpeeds bytes bad cost choices
      (splitAllowance bytes bad cost choices fuel budget left free paid) budget left pivot = speeds)
    (hchildren : ∀ s ∈ speeds, ¬MaskCoverPossible bytes bad cost choices
      fuel (budget - cost s) (maskDiff left (bad s))) :
    ¬MaskCoverPossible bytes bad cost choices (fuel + 1) budget left := by
  intro hcover
  let allowance := splitAllowance bytes bad cost choices fuel budget left free paid
  have hbound (price : ℕ) (used : Finset ℕ)
      (hs : ∀ s ∈ used, s ∈ choices) (hc : used.card ≤ fuel)
      (hb : (∑ s ∈ used, cost s) ≤ budget - price) :
      (∑ s ∈ used, countBytes (left &&& bad s) bytes) ≤ allowance price := by
    let rates := if price = 0 then free else paid
    exact maskPriceBound_valid bytes bad cost choices hd left fuel (budget - price)
      rates.1 rates.2 used hs hc hb
  obtain ⟨s, hs, hchild⟩ :=
    maskCover_split bytes bad cost choices allowance fuel budget left pivot hpivot hbound hcover
  rw [hspeeds] at hs
  exact hchildren s hs hchild

def verifyMaskRejection (bytes : ℕ) (bad cost : ℕ → ℕ) (choices : List ℕ) :
    ℕ → ℕ → ℕ → MaskRejection → Bool
  | fuel, budget, left, .prune a b =>
    decide (maskPriceBound bytes bad cost choices left fuel budget a b < countBytes left bytes)
  | 0, _, _, .split _ _ _ _ => false
  | fuel + 1, budget, left, .split pivot free paid children =>
    let allowance := splitAllowance bytes bad cost choices fuel budget left free paid
    decide (pivot ∈ maskSet (8 * bytes) left) &&
      (children.map Prod.fst ==
        eligibleSpeeds bytes bad cost choices allowance budget left pivot) &&
      children.all (fun (s, child) =>
        verifyMaskRejection bytes bad cost choices fuel (budget - cost s)
          (maskDiff left (bad s)) child)

theorem verifyMaskRejection_sound (bytes : ℕ) (bad cost : ℕ → ℕ) (choices : List ℕ)
    (hd : choices.Nodup) (fuel budget left : ℕ) (cert : MaskRejection)
    (h : verifyMaskRejection bytes bad cost choices fuel budget left cert = true) :
    ¬MaskCoverPossible bytes bad cost choices fuel budget left := by
  induction fuel generalizing budget left cert with
  | zero =>
    cases cert with
    | prune a b =>
      exact maskCover_prune bytes bad cost choices hd 0 budget left a b
        (by simpa [verifyMaskRejection] using h)
    | split => simp [verifyMaskRejection] at h
  | succ fuel ih =>
    cases cert with
    | prune a b =>
      exact maskCover_prune bytes bad cost choices hd (fuel + 1) budget left a b
        (by simpa [verifyMaskRejection] using h)
    | split pivot free paid children =>
      let allowance := splitAllowance bytes bad cost choices fuel budget left free paid
      change (decide (pivot ∈ maskSet (8 * bytes) left) &&
        (children.map Prod.fst == eligibleSpeeds bytes bad cost choices allowance budget left pivot) &&
        children.all _) = true at h
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq,
        List.all_eq_true] at h
      obtain ⟨⟨hpivot, hchildren⟩, hcheck⟩ := h
      apply maskCover_exclude_children bytes bad cost choices hd fuel budget left pivot free paid
        hpivot (children.map Prod.fst) hchildren.symm
      intro s hs
      obtain ⟨⟨r, child⟩, hr, hrs⟩ := List.mem_map.mp hs
      change r = s at hrs
      subst r
      exact ih _ _ _ (hcheck (s, child) hr)

end LonelyRunnerSieve
