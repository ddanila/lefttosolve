import Mathlib

namespace LonelyRunnerSieve

section
variable {Time Speed : Type} [DecidableEq Time] [DecidableEq Speed]

def Covers (bad : Speed → Finset Time) (left : Finset Time)
    (used : Finset Speed) : Prop :=
  ∀ t ∈ left, ∃ s ∈ used, t ∈ bad s

def gain (bad : Speed → Finset Time) (left : Finset Time) (s : Speed) : ℕ :=
  (left ∩ bad s).card

omit [DecidableEq Speed] in
theorem Covers.card_le_sum_gain {bad : Speed → Finset Time} {left : Finset Time}
    {used : Finset Speed} (h : Covers bad left used) :
    left.card ≤ ∑ s ∈ used, gain bad left s := by
  calc
    left.card ≤ (used.biUnion fun s => left ∩ bad s).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨s, hs, hbad⟩ := h t ht
      exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_inter.mpr ⟨ht, hbad⟩⟩
    _ ≤ _ := Finset.card_biUnion_le

def BoundsGains (bad : Speed → Finset Time) (cost : Speed → ℕ) (choices : List Speed)
    (bound : Finset Time → ℕ → ℕ → ℕ) : Prop :=
  ∀ left fuel budget (used : Finset Speed),
    (∀ s ∈ used, s ∈ choices) → used.card ≤ fuel → (∑ s ∈ used, cost s) ≤ budget →
    (∑ s ∈ used, gain bad left s) ≤ bound left fuel budget

-- Charge a fixed amount per selected speed and a surcharge per unit of cost.
-- The excess term then includes only gains above those charges.
def priceBound (bad : Speed → Finset Time) (cost : Speed → ℕ) (pool : Finset Speed)
    (price surcharge : Finset Time → ℕ → ℕ → ℕ)
    (left : Finset Time) (fuel budget : ℕ) : ℕ :=
  let a := price left fuel budget
  let b := surcharge left fuel budget
  a * fuel + b * budget + ∑ s ∈ pool, (gain bad left s - (a + b * cost s))

omit [DecidableEq Speed] in
theorem priceBound_valid (bad : Speed → Finset Time) (cost : Speed → ℕ)
    (pool : Finset Speed) (price surcharge : Finset Time → ℕ → ℕ → ℕ) :
    BoundsGains bad cost pool.toList (priceBound bad cost pool price surcharge) := by
  intro left fuel budget used hchoices hfuel hbudget
  let a := price left fuel budget
  let b := surcharge left fuel budget
  let excess s := gain bad left s - (a + b * cost s)
  have hsub : used ⊆ pool := fun s hs => Finset.mem_toList.mp (hchoices s hs)
  have hsum : (∑ s ∈ used, excess s) ≤ ∑ s ∈ pool, excess s :=
    Finset.sum_le_sum_of_subset hsub
  change _ ≤ a * fuel + b * budget + ∑ s ∈ pool, excess s
  calc
    (∑ s ∈ used, gain bad left s) ≤ ∑ s ∈ used, (a + b * cost s + excess s) := by
      apply Finset.sum_le_sum
      intro s _
      dsimp [excess]
      omega
    _ = a * used.card + b * (∑ s ∈ used, cost s) + ∑ s ∈ used, excess s := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      simp [Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left a hfuel)
      (Nat.mul_le_mul_left b hbudget)) hsum

-- The pivot need only be in the set of uncovered times.
def coverSearch (bad : Speed → Finset Time) (cost : Speed → ℕ)
    (choices : List Speed) (bound : Finset Time → ℕ → ℕ → ℕ)
    (pivot : (left : Finset Time) → left.Nonempty → {t // t ∈ left}) :
    ℕ → ℕ → Finset Time → Bool
  | 0, _, left => decide (left = ∅)
  | fuel + 1, budget, left =>
    if h : left.Nonempty then
      if left.card ≤ bound left (fuel + 1) budget then
        choices.any fun s =>
          decide (cost s ≤ budget ∧ (pivot left h).val ∈ bad s ∧
            left.card ≤ gain bad left s + bound left fuel (budget - cost s)) &&
          coverSearch bad cost choices bound pivot fuel (budget - cost s) (left \ bad s)
      else false
    else true

theorem coverSearch_complete (bad : Speed → Finset Time) (cost : Speed → ℕ)
    (choices : List Speed) (bound : Finset Time → ℕ → ℕ → ℕ)
    (pivot : (left : Finset Time) → left.Nonempty → {t // t ∈ left})
    (hbound : BoundsGains bad cost choices bound)
    (fuel budget : ℕ) (left : Finset Time) (used : Finset Speed)
    (hchoices : ∀ s ∈ used, s ∈ choices)
    (hfuel : used.card ≤ fuel) (hbudget : (∑ s ∈ used, cost s) ≤ budget)
    (hcovers : Covers bad left used) :
    coverSearch bad cost choices bound pivot fuel budget left = true := by
  induction fuel generalizing budget left used with
  | zero =>
    have hu : used = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    have hl : left = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨t, ht⟩
      obtain ⟨s, hs, _⟩ := hcovers t ht
      simp [hu] at hs
    simp [coverSearch, hl]
  | succ fuel ih =>
    rw [coverSearch]
    split
    next h =>
      rw [if_pos (hcovers.card_le_sum_gain.trans (hbound left _ budget used hchoices hfuel hbudget))]
      let t := pivot left h
      obtain ⟨s, hs, ht⟩ := hcovers t.val t.property
      have hcost : cost s + (∑ r ∈ used.erase s, cost r) = ∑ r ∈ used, cost r := by
        rw [← Finset.sum_insert (Finset.notMem_erase s used), Finset.insert_erase hs]
      have hcard := Finset.card_erase_add_one hs
      have hrest : Covers bad (left \ bad s) (used.erase s) := by
        intro q hq
        obtain ⟨hql, hqs⟩ := Finset.mem_sdiff.mp hq
        obtain ⟨r, hr, hqr⟩ := hcovers q hql
        exact ⟨r, Finset.mem_erase.mpr ⟨fun e => hqs (e ▸ hqr), hr⟩, hqr⟩
      have hremain : (used.erase s).card ≤ fuel := by omega
      have hmoney : (∑ r ∈ used.erase s, cost r) ≤ budget - cost s := by omega
      have hother (r) (hr : r ∈ used.erase s) : r ∈ choices :=
        hchoices r (Finset.mem_of_mem_erase hr)
      have hgain : gain bad left s + (∑ r ∈ used.erase s, gain bad left r) =
          ∑ r ∈ used, gain bad left r := by
        rw [← Finset.sum_insert (Finset.notMem_erase s used), Finset.insert_erase hs]
      have hlarge := hbound left fuel (budget - cost s) (used.erase s) hother hremain hmoney
      have hcover := hcovers.card_le_sum_gain
      apply List.any_eq_true.mpr
      refine ⟨s, hchoices s hs, ?_⟩
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq]
      exact ⟨⟨by omega, ht, by omega⟩, ih _ _ _ hother hremain hmoney hrest⟩
    next => rfl

end

end LonelyRunnerSieve
