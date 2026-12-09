import Mask
import Search

namespace LonelyRunnerSieve

def maskCoverSearch (bytes : ℕ) (bad cost : ℕ → ℕ) (choices order : List ℕ)
    (bound : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, left => countBytes left bytes == 0
  | fuel + 1, budget, left =>
    let outstanding := countBytes left bytes
    if outstanding = 0 then true
    else if bound left (fuel + 1) budget < outstanding then false
    else
      match order.find? (fun t => decide (t < 8 * bytes) && left.testBit t) with
      | none => true
      | some t =>
        let boundOdd := bound left fuel budget
        let boundEven := bound left fuel (budget - 1)
        choices.any fun s =>
          let price := cost s
          let allowance := if price = 0 then boundOdd else if price = 1 then boundEven
            else bound left fuel (budget - price)
          decide (price ≤ budget) && (bad s).testBit t &&
            decide (outstanding ≤ countBytes (left &&& bad s) bytes + allowance) &&
            maskCoverSearch bytes bad cost choices order bound fuel
              (budget - price) (maskDiff left (bad s))

theorem maskCoverSearch_complete (bytes : ℕ) (bad cost : ℕ → ℕ) (choices order : List ℕ)
    (bound : ℕ → ℕ → ℕ → ℕ)
    (hbound : ∀ left fuel budget (used : Finset ℕ),
      (∀ s ∈ used, s ∈ choices) → used.card ≤ fuel → (∑ s ∈ used, cost s) ≤ budget →
      (∑ s ∈ used, countBytes (left &&& bad s) bytes) ≤ bound left fuel budget)
    (fuel budget left : ℕ) (used : Finset ℕ)
    (hchoices : ∀ s ∈ used, s ∈ choices)
    (hfuel : used.card ≤ fuel) (hbudget : (∑ s ∈ used, cost s) ≤ budget)
    (hcovers : Covers (fun s => maskSet (8 * bytes) (bad s)) (maskSet (8 * bytes) left) used) :
    maskCoverSearch bytes bad cost choices order bound fuel budget left = true := by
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
    rw [maskCoverSearch]
    dsimp only
    split
    · rfl
    rw [if_neg (not_lt.mpr (hcover.trans htotal))]
    split
    · rfl
    next t hfind =>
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
          bound left fuel (budget - cost s) := by omega
      have hbit := ((mem_maskSet _ _ _).mp hbad).2
      have htail := ih _ _ _ hother hremain hmoney hrest
      refine List.any_eq_true.mpr ⟨s, hchoices s hs, ?_⟩
      have hallow : (if cost s = 0 then bound left fuel budget else
          if cost s = 1 then bound left fuel (budget - 1) else
          bound left fuel (budget - cost s)) = bound left fuel (budget - cost s) := by
        split <;> rename_i h
        · simp [h]
        · split <;> simp_all only
      simp [hwithin, hbit, hall, htail, hallow]

end LonelyRunnerSieve
