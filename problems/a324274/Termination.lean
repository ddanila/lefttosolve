import Descent
import TopRow

namespace A324274

open OMA.S_oeis_a324274

/-- A state from which the move rule eventually has no eligible destination. -/
inductive Stops : State → Prop where
  | final {s : State} : advance s = none → Stops s
  | step {s r : State} : advance s = some r → Stops r → Stops s

theorem Stops.not_infinite {s : State} (hs : Stops s) {p : Square} {t : ℕ}
    (ht : run p t = some s) : ¬ Infinite p := by
  induction hs generalizing t with
  | final h =>
    intro hinf
    have hn : run p (t + 1) = none := by simp [run, ht, h]
    have hh := hinf (t + 1)
    simp [squareAt, hn] at hh
  | step h _ ih =>
    apply ih (t := t + 1)
    simp [run, ht, h]

private theorem three_one_stops (v : Finset Square)
    (hv : ∀ x : ℕ, (x, 0) ∉ v) : Stops ((3, 1), v) := by
  apply Stops.step (r := ((3, 0), insert (3, 0) v))
  · simp [advance, destinations, label, hv]
  apply Stops.step (r := ((1, 0), insert (1, 0) (insert (3, 0) v)))
  · simp [advance, destinations, label, hv]
  apply Stops.step (r := ((0, 0), insert (0, 0) (insert (1, 0) (insert (3, 0) v))))
  · simp [advance, destinations, label, hv]
  apply Stops.step (r := ((2, 0), insert (2, 0) (insert (0, 0) (insert (1, 0) (insert (3, 0) v)))))
  · simp [advance, destinations, label, hv]
  apply Stops.final
  simp [advance, destinations, label]

/-- The short common tail for descents that arrive at the upper-left edge. -/
theorem row_one_stops (v : Finset Square)
    (hv : ∀ q ∈ v, q = (0, 1) ∨ 2 ≤ q.2) :
    Stops ((0, 1), v) := by
  have fresh (q : Square) (hne : q ≠ (0, 1)) (hrow : q.2 < 2) : q ∉ v := by
    intro h
    rcases hv q h with he | he
    · exact hne he
    · omega
  have h21 := fresh (2, 1) (by decide) (by decide)
  have h11 := fresh (1, 1) (by decide) (by decide)
  have h31 := fresh (3, 1) (by decide) (by decide)
  apply Stops.step (r := ((2, 1), insert (2, 1) v))
  · simp [advance, destinations, label, h21]
  apply Stops.step (r := ((1, 1), insert (1, 1) (insert (2, 1) v)))
  · simp [advance, destinations, label, h11]
  apply Stops.step (r := ((3, 1), insert (3, 1) (insert (1, 1) (insert (2, 1) v))))
  · simp [advance, destinations, label, h31]
  apply three_one_stops
  intro x
  simp only [Finset.mem_insert, Prod.mk.injEq, Nat.zero_ne_one, and_false,
    false_or]
  exact fresh (x, 0) (by simp) (by change 0 < 2; decide)

private theorem left_1 (k : ℕ) : label (0, 4 * k + 1) % 2 = 1 := by
  rw [label_parity]
  simp [Nat.add_mod, Nat.mul_mod]

private theorem left_2 (k : ℕ) : label (0, 4 * k + 2) % 2 = 0 := by
  rw [label_parity]
  simp [Nat.add_mod, Nat.mul_mod]

private theorem left_3 (k : ℕ) : label (0, 4 * k + 3) % 2 = 0 := by
  rw [label_parity]
  simp [Nat.add_mod, Nat.mul_mod]

private theorem left_4 (k : ℕ) : label (0, 4 * k + 4) % 2 = 1 := by
  rw [label_parity]
  simp [Nat.add_mod, Nat.mul_mod]

/-- At a left-edge turn, all predecessor rows are at least two higher. -/
def LeftHistory (k : ℕ) (v : Finset Square) : Prop :=
  ∀ q ∈ v, q = (0, 4 * k + 3) ∨ 4 * k + 5 ≤ q.2

theorem left_edge_stops (k : ℕ) (v : Finset Square) (hv : LeftHistory k v) :
    Stops ((0, 4 * k + 3), v) := by
  induction k generalizing v with
  | zero =>
    have h4 : (0, 4) ∉ v := by
      intro h
      rcases hv _ h with he | he <;> contradiction
    have h2 : (0, 2) ∉ v := by
      intro h
      rcases hv _ h with he | he <;> contradiction
    have h1 : (0, 1) ∉ v := by
      intro h
      rcases hv _ h with he | he <;> contradiction
    apply Stops.step (r := ((0, 4), insert (0, 4) v))
    · simp [advance, destinations, label, h4]
    apply Stops.step (r := ((0, 2), insert (0, 2) (insert (0, 4) v)))
    · simp [advance, destinations, label, h2]
    apply Stops.step (r := ((0, 1), insert (0, 1) (insert (0, 2) (insert (0, 4) v))))
    · simp [advance, destinations, label, h1]
    apply row_one_stops
    intro q hq
    simp only [Finset.mem_insert] at hq
    rcases hq with rfl | rfl | rfl | hq
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · rcases hv q hq with rfl | hq
      · exact Or.inr (by decide)
      · exact Or.inr (by omega)
  | succ k ih =>
    let j := k + 1
    change LeftHistory j v at hv
    change Stops ((0, 4 * j + 3), v)
    have fresh (y : ℕ) (hy : y < 4 * j + 5) (hne : y ≠ 4 * j + 3) :
        (0, y) ∉ v := by
      intro h
      rcases hv _ h with he | he
      · exact hne (congrArg Prod.snd he)
      · exact (Nat.not_le_of_lt hy) he
    have hright : label (1, 4 * j + 3) % 2 = 0 := by
      rw [show (1, 4 * j + 3) = (0 + 1, 4 * j + 3) by rfl, parity_right]
      have h := left_3 j
      omega
    let v₄ := insert (0, 4 * j + 4) v
    let v₂ := insert (0, 4 * j + 2) v₄
    let v₁ := insert (0, 4 * j + 1) v₂
    let vnext := insert (0, 4 * k + 3) v₁
    apply Stops.step (r := ((0, 4 * j + 4), v₄))
    · simp [advance, destinations, left_3, left_2, hright, left_4, v₄,
        fresh (4 * j + 4) (by omega) (by omega)]
    apply Stops.step (r := ((0, 4 * j + 2), v₂))
    · simp [advance, destinations, left_4, left_2, v₂, v₄,
        fresh (4 * j + 2) (by omega) (by omega)]
    apply Stops.step (r := ((0, 4 * j + 1), v₁))
    · simp [advance, destinations, left_2, left_1, v₁, v₂, v₄,
        fresh (4 * j + 1) (by omega) (by omega)]
    apply Stops.step (r := ((0, 4 * k + 3), vnext))
    · have hj : 2 ≤ 4 * j + 1 := by dsimp [j]; omega
      have hstep : 4 * j + 1 - 2 = 4 * k + 3 := by dsimp [j]; omega
      simp [advance, destinations, left_1, left_3, hj, hstep, vnext, v₁, v₂, v₄,
        fresh (4 * k + 3) (by dsimp [j]; omega) (by dsimp [j]; omega)]
      dsimp [j]
      omega
    apply ih
    intro q hq
    simp only [vnext, v₁, v₂, v₄, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | rfl | rfl | hq
    · exact Or.inl rfl
    · exact Or.inr (by dsimp [j]; omega)
    · exact Or.inr (by dsimp [j]; omega)
    · exact Or.inr (by dsimp [j]; omega)
    · rcases hv q hq with rfl | h
      · exact Or.inr (by dsimp [j]; omega)
      · exact Or.inr (by dsimp [j] at h; omega)

theorem retreat_changes_parity {p q : Square} (h : retreat p = some q) :
    label q % 2 ≠ label p % 2 := by
  have hv : DescendingHistory (p, {p}) := DescentFrom.initial.history
  exact (advance_spec (retreat_advance hv h)).2.1

private theorem left_turn_predecessor {p : Square} {k : ℕ}
    (h : retreat p = some (0, 4 * k + 3)) : p = (0, 4 * k + 5) := by
  rcases p with ⟨x, y⟩
  have he := retreat_changes_parity h
  rw [left_3] at he
  have hodd : label (x, y) % 2 ≠ 0 := Ne.symm he
  simp only [retreat, if_neg hodd] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    congr 1 <;> omega
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
    · contradiction

theorem left_descent_stops {p : Square} {k : ℕ} {v : Finset Square}
    (hd : DescentFrom p ((0, 4 * k + 3), v)) :
    Stops ((0, 4 * k + 3), v) := by
  apply left_edge_stops
  cases hd with
  | initial =>
    intro q hq
    exact Or.inl (Finset.mem_singleton.mp hq)
  | step prior hr =>
    have hpre := left_turn_predecessor hr
    intro q hq
    rcases Finset.mem_insert.mp hq with he | he
    · exact Or.inl he
    · have hrow := (prior.history q he).2
      rw [hpre] at hrow
      exact Or.inr hrow

theorem retreat_even_inverse {p q : Square} (hp : label p % 2 = 0)
    (h : retreat p = some q) :
    (p = (q.1, q.2 + 1) ∧ (p.1 + p.2) % 2 = 0) ∨
      (p = (q.1 + 1, q.2) ∧ (p.1 + p.2) % 2 ≠ 0) := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [retreat, hp, if_true] at h
  split at h
  · rename_i hpar
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨Prod.ext (by omega) (by omega), hpar⟩
    · contradiction
  · rename_i hpar
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr ⟨Prod.ext (by omega) (by omega), hpar⟩
    · contradiction

theorem retreat_odd_inverse {p q : Square} (hp : label p % 2 ≠ 0)
    (h : retreat p = some q) :
    p = (q.1, q.2 + 2) ∨ (p = (q.1 + 2, q.2) ∧ p.2 < 2) := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [retreat, if_neg hp] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl (Prod.ext (by omega) (by omega))
  · rename_i hy
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr ⟨Prod.ext (by omega) (by omega), by omega⟩
    · contradiction

private theorem corner_predecessor {p : Square} {y : ℕ} (hy : y = 0 ∨ y = 1)
    (h : retreat p = some (y, y)) : p = (y + 1, y) := by
  have hp := retreat_changes_parity h
  have hodd : label (y, y) % 2 = 1 := by rcases hy with rfl | rfl <;> decide
  rw [hodd] at hp
  have hp' : label p % 2 = 0 := by omega
  rcases retreat_even_inverse hp' h with ⟨he, hpar⟩ | ⟨he, _⟩
  · rw [he] at hpar
    omega
  · exact he

theorem corner_row_one_stops {p : Square} {v : Finset Square}
    (hd : DescentFrom p ((0, 1), v)) : Stops ((0, 1), v) := by
  apply row_one_stops
  cases hd with
  | initial =>
    intro q hq
    exact Or.inl (Finset.mem_singleton.mp hq)
  | step prior hr =>
    rename_i prev past
    have hp := retreat_changes_parity hr
    have hone : label (0, 1) % 2 = 1 := by decide
    rw [hone] at hp
    have he : label prev % 2 = 0 := by omega
    have hinv := retreat_even_inverse he hr
    have hpre : prev = (0, 2) := by
      rcases hinv with ⟨h, _⟩ | ⟨h, hn⟩
      · exact h
      · rw [h] at hn
        exact False.elim (hn (by decide))
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · exact Or.inl h
    · have hrow := (prior.history q h).2
      rw [hpre] at hrow
      exact Or.inr hrow

private theorem corner_diagonal_stops (v : Finset Square)
    (hv : ∀ x : ℕ, (x, 0) ∉ v) (hf : (3, 1) ∉ v) :
    Stops ((1, 1), v) := by
  apply Stops.step (r := ((3, 1), insert (3, 1) v))
  · simp [advance, destinations, label, hf]
  apply three_one_stops
  intro x
  simp [hv]

private theorem prior_two_one {p : Square} {v : Finset Square}
    (hd : DescentFrom p ((2, 1), v)) : (3, 1) ∉ v := by
  cases hd with
  | initial => decide
  | step prior hr =>
    have hpar := retreat_changes_parity hr
    have hzero : label (2, 1) % 2 = 0 := by decide
    rw [hzero] at hpar
    rcases retreat_odd_inverse (Ne.symm hpar) hr with hp | ⟨hp, _⟩
    · intro hh
      rcases Finset.mem_insert.mp hh with he | hh
      · contradiction
      · have hrow := (prior.history _ hh).2
        rw [hp] at hrow
        exact (by decide : ¬3 ≤ 1) hrow
    · intro hh
      rcases Finset.mem_insert.mp hh with he | hh
      · contradiction
      · have hcol := (prior.history _ hh).1
        rw [hp] at hcol
        exact (by decide : ¬4 ≤ 3) hcol

theorem corner_diagonal_descent_stops {p : Square} {v : Finset Square}
    (hd : DescentFrom p ((1, 1), v)) : Stops ((1, 1), v) := by
  apply corner_diagonal_stops
  · intro x hx
    have hh := (hd.history _ hx).2
    exact (by decide : ¬1 ≤ 0) hh
  · cases hd with
    | initial => decide
    | step prior hr =>
      have hpre := corner_predecessor (Or.inr rfl) hr
      rw [hpre] at prior
      intro hh
      rcases Finset.mem_insert.mp hh with he | hh
      · contradiction
      · exact prior_two_one prior hh

theorem DescentFrom.reached {p : Square} {s : State} (hd : DescentFrom p s) :
    ∃ t, run p t = some s := by
  induction hd with
  | initial => exact ⟨0, rfl⟩
  | step hd hr ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 1, ?_⟩
    rw [run, ht]
    exact retreat_advance hd.history hr

private def remaining (s : State) : ℕ → Option State
  | 0 => some s
  | n + 1 => (advance s).bind (fun t => remaining t n)

private theorem stops_of_remaining_none (n : ℕ) (s : State)
    (h : remaining s n = none) : Stops s := by
  induction n generalizing s with
  | zero => simp [remaining] at h
  | succ n ih =>
    cases he : advance s with
    | none => exact Stops.final he
    | some r =>
      exact Stops.step he (ih r (by simpa [remaining, he] using h))

private theorem origin_stops : Stops ((0, 0), {(0, 0)}) :=
  stops_of_remaining_none 20 _ (by decide +kernel)

theorem origin_turn {p : Square} {v : Finset Square}
    (hd : DescentFrom p ((0, 0), v)) :
    Stops ((0, 0), v) ∨ ∃ s, DescentFrom p s ∧ TopBlock 0 s := by
  cases hd with
  | initial => exact Or.inl origin_stops
  | step prior hr =>
    rename_i prev past
    have hpre := corner_predecessor (Or.inl rfl) hr
    rw [hpre] at prior
    have classify {w : Finset Square} (hprior : DescentFrom p ((1, 0), w)) :
        TopBlock 0 ((1, 0), w) ∨ ((3, 0) ∈ w ∧ (2, 0) ∉ w) := by
      cases hprior with
      | initial =>
        left
        exact ⟨rfl, by intro x; simp⟩
      | step before hstep =>
        have hpar := retreat_changes_parity hstep
        have hzero : label (1, 0) % 2 = 0 := by decide
        rw [hzero] at hpar
        rcases retreat_odd_inverse (Ne.symm hpar) hstep with hpos | ⟨hpos, _⟩
        · left
          refine ⟨rfl, ?_⟩
          intro x
          simp only [Nat.mul_zero, Nat.zero_add, Nat.not_lt_zero, false_or, Finset.mem_insert,
            Prod.mk.injEq, and_true]
          constructor
          · rintro (hx | hx)
            · exact hx
            · have hrow := (before.history _ hx).2
              rw [hpos] at hrow
              change 2 ≤ 0 at hrow
              omega
          · exact Or.inl
        · right
          constructor
          · apply Finset.mem_insert.mpr
            right
            have hex := before.reached
            obtain ⟨t, ht⟩ := hex
            have hx : squareAt p t = some (3, 0) := by simp [squareAt, ht, hpos]
            exact run_visited ht hx (Nat.le_refl _)
          · intro hx
            rcases Finset.mem_insert.mp hx with hx | hx
            · contradiction
            · have hcol := (before.history _ hx).1
              rw [hpos] at hcol
              exact (by decide : ¬3 ≤ 2) hcol
    rcases classify prior with h | ⟨h3, h2⟩
    · exact Or.inr ⟨_, prior, h⟩
    · left
      apply Stops.step (r := ((2, 0), insert (2, 0) (insert (0, 0) past)))
      · simp [advance, destinations, label, h2]
      apply Stops.final
      simp [advance, destinations, label, h3]

/-- The remaining boundary proof needed for the classification is the top-edge turn. -/
theorem classification_of_top_termination
    (htop : ∀ (p : Square) (k : ℕ) (v : Finset Square),
      DescentFrom p ((4 * k + 2, 0), v) → Stops ((4 * k + 2, 0), v)) :
    Infinite (1, 0) ∧
      ∀ p : Square, Infinite p →
        ∃ t : ℕ, squareAt p t = some (1, 0) ∧
          (∀ n < t, ∀ x : ℕ, squareAt p n ≠ some (x, 0)) ∧
          ∀ n, squareAt p (t + n) = squareAt (1, 0) n := by
  refine ⟨square_two_infinite, ?_⟩
  intro p hInf
  obtain ⟨t, ⟨q, v⟩, ht, hd, hturn⟩ := reaches_turn p
  change retreat q = none at hturn
  rcases turn_forms hturn with ⟨k, hk⟩ | ⟨k, hk⟩ | he | he | he
  · subst q
    exact False.elim ((htop p k v hd).not_infinite ht hInf)
  · subst q
    exact False.elim ((left_descent_stops hd).not_infinite ht hInf)
  · subst q
    rcases origin_turn hd with hs | ⟨s, hds, hblock⟩
    · exact False.elim (hs.not_infinite ht hInf)
    · obtain ⟨u, hu⟩ := hds.reached
      exact ⟨u, escape_from_topBlock hu hblock⟩
  · subst q
    exact False.elim ((corner_row_one_stops hd).not_infinite ht hInf)
  · subst q
    exact False.elim ((corner_diagonal_descent_stops hd).not_infinite ht hInf)

end A324274
