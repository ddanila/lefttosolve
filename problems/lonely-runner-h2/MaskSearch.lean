import Mask
import Search

namespace LonelyRunnerSieve

inductive MaskStep where
  | done (result : Bool)
  | branches (children : List (ℕ × ℕ))
  deriving DecidableEq

def maskCoverStep (bytes : ℕ) (bad cost : ℕ → ℕ) (choices order : List ℕ)
    {State : Type} (prepare : ℕ → State) (getGain : State → ℕ → ℕ)
    (bound : State → ℕ → ℕ → ℕ) (fuel budget left : ℕ) : MaskStep :=
  let outstanding := countBytes left bytes
  if outstanding = 0 then .done true
  else if fuel = 0 then
    .done (choices.any fun s =>
      decide (cost s ≤ budget) && countBytes (maskDiff left (bad s)) bytes == 0)
  else
    let state := prepare left
    if bound state (fuel + 1) budget < outstanding then .done false
    else
      match order.find? (fun t => decide (t < 8 * bytes) && left.testBit t) with
      | none => .done true
      | some t =>
        let boundOdd := bound state fuel budget
        let boundEven := bound state fuel (budget - 1)
        .branches (choices.filterMap fun s =>
          let price := cost s
          let allowance := if price = 0 then boundOdd else if price = 1 then boundEven
            else bound state fuel (budget - price)
          if decide (price ≤ budget) && (bad s).testBit t &&
              decide (outstanding ≤ getGain state s + allowance) then
            some (budget - price, maskDiff left (bad s))
          else none)

def maskCoverSearch (bytes : ℕ) (bad cost : ℕ → ℕ) (choices order : List ℕ)
    {State : Type} (prepare : ℕ → State) (getGain : State → ℕ → ℕ)
    (bound : State → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, left => countBytes left bytes == 0
  | fuel + 1, budget, left =>
    match maskCoverStep bytes bad cost choices order prepare getGain bound fuel budget left with
    | .done result => result
    | .branches children => children.any fun (remaining, next) =>
      maskCoverSearch bytes bad cost choices order prepare getGain bound fuel remaining next


theorem maskCoverSearch_complete (bytes : ℕ) (bad cost : ℕ → ℕ) (choices order : List ℕ)
    {State : Type} (prepare : ℕ → State) (getGain : State → ℕ → ℕ)
    (bound : State → ℕ → ℕ → ℕ)
    (hget : ∀ left s, s ∈ choices → getGain (prepare left) s =
      countBytes (left &&& bad s) bytes)
    (hbound : ∀ left fuel budget (used : Finset ℕ),
      (∀ s ∈ used, s ∈ choices) → used.card ≤ fuel → (∑ s ∈ used, cost s) ≤ budget →
      (∑ s ∈ used, countBytes (left &&& bad s) bytes) ≤ bound (prepare left) fuel budget)
    (fuel budget left : ℕ) (used : Finset ℕ)
    (hchoices : ∀ s ∈ used, s ∈ choices)
    (hfuel : used.card ≤ fuel) (hbudget : (∑ s ∈ used, cost s) ≤ budget)
    (hcovers : Covers (fun s => maskSet (8 * bytes) (bad s)) (maskSet (8 * bytes) left) used) :
    maskCoverSearch bytes bad cost choices order prepare getGain bound fuel budget left = true := by
  induction fuel generalizing budget left used with
  | zero =>
    have hu : used = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    have hcard := hcovers.card_le_sum_gain
    simp [hu] at hcard
    simp [maskCoverSearch, countBytes_eq_card, hcard]
  | succ fuel ih =>
    have gainEq (s) : gain (fun s => maskSet (8 * bytes) (bad s))
        (maskSet (8 * bytes) left) s = countBytes (left &&& bad s) bytes := by
      rw [countBytes_eq_card, maskSet_and]
      rfl
    have hcover := hcovers.card_le_sum_gain
    simp only [gainEq] at hcover
    rw [← countBytes_eq_card] at hcover
    have htotal := hbound left (fuel + 1) budget used hchoices hfuel hbudget
    rw [maskCoverSearch, maskCoverStep]
    dsimp only
    by_cases hout : countBytes left bytes = 0
    · simp [hout]
    rw [if_neg hout]
    by_cases hone : fuel = 0
    · rw [if_pos hone]
      have hn : (maskSet (8 * bytes) left).Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro he
        apply hout
        simp [countBytes_eq_card, he]
      obtain ⟨t, ht⟩ := hn
      obtain ⟨s, hs, _⟩ := hcovers t ht
      have hsingle : used = {s} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        exact ⟨hs, fun r hr => Finset.card_le_one.mp (by omega) r hr s hs⟩
      have hsbudget : cost s ≤ budget := by simpa [hsingle] using hbudget
      have hdiff : maskSet (8 * bytes) (maskDiff left (bad s)) = ∅ := by
        rw [maskSet_diff]
        apply Finset.sdiff_eq_empty_iff_subset.mpr
        intro q hq
        obtain ⟨r, hr, hqr⟩ := hcovers q hq
        have hre : r = s := by simpa [hsingle] using hr
        simpa [hre] using hqr
      apply List.any_eq_true.mpr
      exact ⟨s, hchoices s hs, by simp [hsbudget, countBytes_eq_card, hdiff]⟩
    rw [if_neg hone, if_neg (not_lt.mpr (hcover.trans htotal))]
    cases hfind : order.find? (fun t => decide (t < 8 * bytes) && left.testBit t) with
    | none => rfl
    | some t =>
      have hit : t ∈ maskSet (8 * bytes) left := by
        have htest := List.find?_some hfind
        simpa [mem_maskSet, Bool.and_eq_true_iff] using htest
      obtain ⟨s, hs, hbad⟩ := hcovers t hit
      have hcost : cost s + (∑ r ∈ used.erase s, cost r) = ∑ r ∈ used, cost r := by
        rw [← Finset.sum_insert (Finset.notMem_erase s used), Finset.insert_erase hs]
      have hcard := Finset.card_erase_add_one hs
      have hwithin : cost s ≤ budget := by omega
      have hremain : (used.erase s).card ≤ fuel := by omega
      have hmoney : (∑ r ∈ used.erase s, cost r) ≤ budget - cost s := by omega
      have hother (r) (hr : r ∈ used.erase s) : r ∈ choices :=
        hchoices r (Finset.mem_of_mem_erase hr)
      have hrest : Covers (fun r => maskSet (8 * bytes) (bad r))
          (maskSet (8 * bytes) (maskDiff left (bad s))) (used.erase s) := by
        rw [maskSet_diff]
        intro q hq
        obtain ⟨hql, hqs⟩ := Finset.mem_sdiff.mp hq
        obtain ⟨r, hr, hqr⟩ := hcovers q hql
        exact ⟨r, Finset.mem_erase.mpr ⟨fun e => hqs (e ▸ hqr), hr⟩, hqr⟩
      have hgain : countBytes (left &&& bad s) bytes +
          (∑ r ∈ used.erase s, countBytes (left &&& bad r) bytes) =
          ∑ r ∈ used, countBytes (left &&& bad r) bytes := by
        rw [← Finset.sum_insert (f := fun r => countBytes (left &&& bad r) bytes)
          (Finset.notMem_erase s used), Finset.insert_erase hs]
      have hlarge := hbound left fuel (budget - cost s) (used.erase s) hother hremain hmoney
      have hall : countBytes left bytes ≤ countBytes (left &&& bad s) bytes +
          bound (prepare left) fuel (budget - cost s) := by omega
      have hbit := ((mem_maskSet _ _ _).mp hbad).2
      have htail := ih _ _ _ hother hremain hmoney hrest
      have hallow : (if cost s = 0 then bound (prepare left) fuel budget else
          if cost s = 1 then bound (prepare left) fuel (budget - 1) else
          bound (prepare left) fuel (budget - cost s)) = bound (prepare left) fuel (budget - cost s) := by
        split <;> rename_i h
        · simp [h]
        · split <;> simp_all only
      apply List.any_eq_true.mpr
      refine ⟨(budget - cost s, maskDiff left (bad s)), ?_, htail⟩
      apply List.mem_filterMap.mpr
      refine ⟨s, hchoices s hs, ?_⟩
      simp [hwithin, hbit, hall, hallow, hget left s (hchoices s hs)]

end LonelyRunnerSieve
