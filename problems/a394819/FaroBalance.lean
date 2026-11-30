import FaroTable

namespace A394819

open scoped BigOperators

private theorem sumDegrees {γ : Type*} (s : Finset γ) (degree : γ → ℕ)
    (h : ∀ x ∈ s, degree x = 1 ∨ degree x = 2) :
    (∑ x ∈ s, degree x) = s.card + (s.filter fun x => degree x = 2).card := by
  calc
    (∑ x ∈ s, degree x) = ∑ x ∈ s, ((1 : ℕ) + if degree x = 2 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      rcases h x hx with h₁ | h₂
      · simp [h₁]
      · simp [h₂]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_boole]
      simp

/-- When every vertex has degree one or two, each degree-two vertex
contributes one extra edge to the count on its side. -/
theorem card_add_eq_of_degrees {α β : Type*} (left : Finset α) (right : Finset β)
    (edge : α → β → Prop) [DecidableRel edge]
    (hleft : ∀ a ∈ left, (right.filter (edge a)).card = 1 ∨ (right.filter (edge a)).card = 2)
    (hright : ∀ b ∈ right,
      (left.filter fun a => edge a b).card = 1 ∨ (left.filter fun a => edge a b).card = 2) :
    left.card + (left.filter fun a => (right.filter (edge a)).card = 2).card =
      right.card + (right.filter fun b => (left.filter fun a => edge a b).card = 2).card := by
  let dL (a : α) := (right.filter (edge a)).card
  let dR (b : β) := (left.filter fun a => edge a b).card
  have equalSum : (∑ a ∈ left, dL a) = ∑ b ∈ right, dR b := by
    calc
      (∑ a ∈ left, dL a) = ∑ a ∈ left, ∑ b ∈ right, if edge a b then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        exact (Finset.sum_boole (edge a) right).symm
      _ = ∑ b ∈ right, ∑ a ∈ left, if edge a b then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_boole (fun a => edge a b) left
  rw [sumDegrees left dL hleft, sumDegrees right dR hright] at equalSum
  exact equalSum

theorem card_eq_of_balanced_degrees {α β : Type*} (left : Finset α) (right : Finset β)
    (edge : α → β → Prop) [DecidableRel edge]
    (hleft : ∀ a ∈ left, (right.filter (edge a)).card = 1 ∨ (right.filter (edge a)).card = 2)
    (hright : ∀ b ∈ right,
      (left.filter fun a => edge a b).card = 1 ∨ (left.filter fun a => edge a b).card = 2)
    (hbalance :
      (left.filter fun a => (right.filter (edge a)).card = 2).card =
        (right.filter fun b => (left.filter fun a => edge a b).card = 2).card) :
    left.card = right.card := by
  have he := card_add_eq_of_degrees left right edge hleft hright
  exact Nat.add_right_cancel (he.trans (congrArg (right.card + ·) hbalance.symm))

/-- A verified split and merge balance on table entries proves equality
of the labeled-deck counts at the two widths. -/
theorem permutationCount_eq_of_balanced_patterns {n width width' : ℕ}
    (hn : 0 < n) (hw : 0 < width) (hw' : 0 < width')
    (edge : List ℕ → List ℕ → Prop) [DecidableRel edge]
    (h :
      let left := ((patternTable width n)[n]!).toFinset
      let right := ((patternTable width' n)[n]!).toFinset
      (∀ a ∈ left, (right.filter (edge a)).card = 1 ∨ (right.filter (edge a)).card = 2) ∧
      (∀ b ∈ right, (left.filter fun a => edge a b).card = 1 ∨
        (left.filter fun a => edge a b).card = 2) ∧
      (left.filter fun a => (right.filter (edge a)).card = 2).card =
        (right.filter fun b => (left.filter fun a => edge a b).card = 2).card) :
    OMA.S_oeis_a394819.permutationCount n width =
      OMA.S_oeis_a394819.permutationCount n width' := by
  obtain ⟨hl, hr, hb⟩ := h
  have hc := card_eq_of_balanced_degrees _ _ edge hl hr hb
  rw [List.toFinset_card_of_nodup (patternTable_last_nodup width n),
      List.toFinset_card_of_nodup (patternTable_last_nodup width' n)] at hc
  change patternCount n width = patternCount n width' at hc
  rw [permutationCount_eq_patternCount hw hn, permutationCount_eq_patternCount hw' hn, hc]

end A394819
