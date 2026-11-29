import Geometry

namespace A324274

open OMA.S_oeis_a324274

/-- The first backward move, without consulting the visit history. -/
def retreat (p : Square) : Option Square :=
  let (x, y) := p
  if label p % 2 = 0 then
    if (x + y) % 2 = 0 then
      if 1 ≤ y then some (x, y - 1) else none
    else
      if 1 ≤ x then some (x - 1, y) else none
  else
    if 2 ≤ y then some (x, y - 2)
    else if 2 ≤ x then some (x - 2, y) else none

/-- Every earlier square lies weakly below and to the right of the current one. -/
def DescendingHistory (s : State) : Prop :=
  ∀ q ∈ s.2, s.1.1 ≤ q.1 ∧ s.1.2 ≤ q.2

theorem retreat_decreases {p q : Square} (hq : retreat p = some q) :
    q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ q.1 + q.2 < p.1 + p.2 := by
  rcases p with ⟨x, y⟩
  simp only [retreat] at hq
  split_ifs at hq <;> cases hq <;> omega

private theorem unseen_up {x y d : ℕ} {v : Finset Square}
    (hv : DescendingHistory ((x, y), v)) (hd : 0 < d) (hy : d ≤ y) :
    (x, y - d) ∉ v := by
  intro h
  have hh := (hv _ h).2
  dsimp at hh
  omega

private theorem unseen_left {x y d : ℕ} {v : Finset Square}
    (hv : DescendingHistory ((x, y), v)) (hd : 0 < d) (hx : d ≤ x) :
    (x - d, y) ∉ v := by
  intro h
  have hh := (hv _ h).1
  dsimp at hh
  omega

theorem retreat_advance {p q : Square} {v : Finset Square}
    (hv : DescendingHistory (p, v)) (hq : retreat p = some q) :
    advance (p, v) = some (q, insert q v) := by
  rcases p with ⟨x, y⟩
  by_cases hp : label (x, y) % 2 = 0
  · by_cases hs : (x + y) % 2 = 0
    · by_cases hy : 1 ≤ y
      · simp only [retreat, hp, hs, hy, if_true, Option.some.injEq] at hq
        subst q
        have he := parity_down x (y - 1)
        rw [show y - 1 + 1 = y by omega, hp] at he
        have hopp : label (x, y - 1) % 2 = 1 := by omega
        simp [advance, destinations, hp, hy, hopp, unseen_up hv (by decide : 0 < 1) hy]
      · simp [retreat, hp, hs, hy] at hq
    · by_cases hx : 1 ≤ x
      · simp only [retreat, hp, hs, hx, if_true, if_false, Option.some.injEq] at hq
        subst q
        have he := parity_right (x - 1) y
        rw [show x - 1 + 1 = x by omega, hp] at he
        have hopp : label (x - 1, y) % 2 = 1 := by omega
        have hleft := unseen_left hv (by decide : 0 < 1) hx
        by_cases hy : 1 ≤ y
        · have hu := parity_down x (y - 1)
          rw [show y - 1 + 1 = y by omega, hp] at hu
          have hsame : label (x, y - 1) % 2 = 0 := by omega
          simp [advance, destinations, hp, hx, hy, hopp, hleft, hsame]
        · simp [advance, destinations, hp, hx, hy, hopp, hleft]
      · simp [retreat, hp, hs, hx] at hq
  · have hp1 : label (x, y) % 2 = 1 := by omega
    by_cases hy : 2 ≤ y
    · simp only [retreat, hp, hy, if_true, if_false, Option.some.injEq] at hq
      subst q
      have he := parity_down_two x (y - 2)
      rw [show y - 2 + 2 = y by omega] at he
      have hopp : label (x, y - 2) % 2 = 0 := by omega
      simp [advance, destinations, hp1, hy, hopp, unseen_up hv (by decide : 0 < 2) hy]
    · by_cases hx : 2 ≤ x
      · simp only [retreat, hp, hx, hy, if_true, if_false, Option.some.injEq] at hq
        subst q
        have he := parity_right_two (x - 2) y
        rw [show x - 2 + 2 = x by omega] at he
        have hopp : label (x - 2, y) % 2 = 0 := by omega
        simp [advance, destinations, hp1, hx, hy, hopp, unseen_left hv (by decide : 0 < 2) hx]
      · simp [retreat, hp, hx, hy] at hq

theorem retreat_preserves {p q : Square} {v : Finset Square}
    (hv : DescendingHistory (p, v)) (hq : retreat p = some q) :
    DescendingHistory (q, insert q v) := by
  obtain ⟨hx, hy, _⟩ := retreat_decreases hq
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨hx.trans (hv r hr).1, hy.trans (hv r hr).2⟩

/-- The strictly descending part of a walk, including its exact visit history. -/
inductive DescentFrom (p : Square) : State → Prop where
  | initial : DescentFrom p (p, {p})
  | step {q r : Square} {v : Finset Square} :
      DescentFrom p (q, v) → retreat q = some r →
      DescentFrom p (r, insert r v)

theorem DescentFrom.history {p : Square} {s : State} (h : DescentFrom p s) :
    DescendingHistory s := by
  induction h with
  | initial =>
    intro q hq
    have he : q = p := Finset.mem_singleton.mp hq
    subst q
    exact ⟨le_rfl, le_rfl⟩
  | step _ hq ih => exact retreat_preserves ih hq

private theorem reaches_turn_from (p : Square) (m : ℕ) :
    ∀ (t : ℕ) (s : State), run p t = some s → DescentFrom p s →
      s.1.1 + s.1.2 = m →
      ∃ u : ℕ, ∃ r : State, run p u = some r ∧ DescentFrom p r ∧ retreat r.1 = none := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rintro t ⟨q, v⟩ ht hd hm
    cases he : retreat q with
    | none => exact ⟨t, (q, v), ht, hd, he⟩
    | some r =>
      have hnext : run p (t + 1) = some (r, insert r v) := by
        rw [run, ht]
        exact retreat_advance hd.history he
      have hlt : r.1 + r.2 < m := (retreat_decreases he).2.2.trans_eq hm
      exact ih _ hlt (t + 1) (r, insert r v) hnext (hd.step he) rfl

theorem reaches_turn (p : Square) :
    ∃ t : ℕ, ∃ s : State, run p t = some s ∧ DescentFrom p s ∧ retreat s.1 = none :=
  reaches_turn_from p (p.1 + p.2) 0 (p, {p}) rfl .initial rfl

theorem turn_forms {p : Square} (h : retreat p = none) :
    (∃ k : ℕ, p = (4 * k + 2, 0)) ∨
    (∃ k : ℕ, p = (0, 4 * k + 3)) ∨
    p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by
  rcases p with ⟨x, y⟩
  simp only [retreat] at h
  by_cases hp : label (x, y) % 2 = 0
  · by_cases hd : (x + y) % 2 = 0
    · have hy : y = 0 := by
        by_contra! hy
        simp [hp, hd, show 1 ≤ y by omega] at h
      subst y
      refine Or.inl ⟨x / 4, ?_⟩
      have he := label_parity x 0
      rw [hp] at he
      simp only [Nat.add_zero, Prod.mk.injEq, and_true] at he ⊢
      split_ifs at he <;> omega
    · have hx : x = 0 := by
        by_contra! hx
        simp [hp, hd, show 1 ≤ x by omega] at h
      subst x
      refine Or.inr (Or.inl ⟨y / 4, ?_⟩)
      have he := label_parity 0 y
      rw [hp] at he
      simp only [Nat.zero_add, Prod.mk.injEq, true_and] at he ⊢
      split_ifs at he <;> omega
  · have hy : y < 2 := by
      by_contra! hy
      simp [hp, hy] at h
    have hx : x < 2 := by
      by_contra! hx
      simp [hp, show ¬2 ≤ y by omega, hx] at h
    interval_cases x
    · interval_cases y
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · interval_cases y
      · exact False.elim (hp (by decide))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

end A324274
