import TopTurn

namespace A324274

open OMA.S_oeis_a324274

/-- The top-row portion of the visit set accumulated by the downward sweep. -/
def roof (n : ℕ) : Finset Square := (Finset.range n).image fun x => (x, 0)

theorem mem_roof (p : Square) (n : ℕ) : p ∈ roof n ↔ p.1 < n ∧ p.2 = 0 := by
  rcases p with ⟨x, y⟩
  simp only [roof, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨z, hz, rfl, hy⟩
    exact ⟨hz, hy.symm⟩
  · exact fun ⟨hx, hy⟩ => ⟨x, hx, rfl, hy.symm⟩

private theorem top_par (k r : ℕ) :
    label (4 * k + r, 0) % 2 = (if r % 4 = 1 ∨ r % 4 = 2 then 0 else 1) := by
  have h : (4 * k + r) % 4 = r % 4 := by omega
  rw [label_parity]
  simp only [Nat.add_zero, h]
  split <;> decide

/-- Each block below a turning square is visited before leaving the top row. -/
theorem top_down_stops (k : ℕ) (v : Finset Square)
    (hrow : ∀ x < 4 * k + 4, (x, 0) ∈ v ↔ x = 4 * k + 2)
    (h02 : (0, 2) ∉ v)
    (htail : Stops ((0, 2), insert (0, 2) (v ∪ roof (4 * k + 4)))) :
    Stops ((4 * k + 2, 0), v) := by
  induction k generalizing v with
  | zero =>
    have h2 : (2, 0) ∈ v := (hrow 2 (by decide)).mpr rfl
    have h3 : (3, 0) ∉ v := by rw [hrow _ (by decide)]; decide
    have h1 : (1, 0) ∉ v := by rw [hrow _ (by decide)]; decide
    have h0 : (0, 0) ∉ v := by rw [hrow _ (by decide)]; decide
    let v₃ := insert (3, 0) v
    let v₁ := insert (1, 0) v₃
    let v₀ := insert (0, 0) v₁
    have he : v₀ = v ∪ roof 4 := by
      ext ⟨x, y⟩
      simp only [v₀, v₁, v₃, Finset.mem_insert, Finset.mem_union, mem_roof, Prod.mk.injEq]
      by_cases hy : y = 0
      · subst y
        by_cases hx : x < 4
        · rw [hrow x hx]
          omega
        · simp [show x ≠ 0 by omega, show x ≠ 1 by omega, show x ≠ 3 by omega, hx]
      · simp [hy]
    apply Stops.step (r := ((3, 0), v₃))
    · simp [advance, destinations, label, v₃, h3]
    apply Stops.step (r := ((1, 0), v₁))
    · simp [advance, destinations, label, v₁, v₃, h1]
    apply Stops.step (r := ((0, 0), v₀))
    · simp [advance, destinations, label, v₀, v₁, v₃, h0]
    apply Stops.step (r := ((0, 2), insert (0, 2) v₀))
    · simp [advance, destinations, label, v₀, v₁, v₃, h2, h02]
    rw [he]
    exact htail
  | succ k ih =>
    have hbound : 4 * (k + 1) + 4 = 4 * k + 8 := by omega
    have hcol : 4 * (k + 1) + 2 = 4 * k + 6 := by omega
    simp only [hbound, hcol] at hrow htail ⊢
    let v₇ := insert (4 * k + 7, 0) v
    let v₅ := insert (4 * k + 5, 0) v₇
    let v₄ := insert (4 * k + 4, 0) v₅
    let v₂ := insert (4 * k + 2, 0) v₄
    have fresh (x : ℕ) (h₁ : x < 4 * k + 8) (h₂ : x ≠ 4 * k + 6) :
        (x, 0) ∉ v := by rw [hrow x h₁]; exact h₂
    apply Stops.step (r := ((4 * k + 7, 0), v₇))
    · have h1 : 1 ≤ 4 * k + 6 := by omega
      have hsub : 4 * k + 6 - 1 = 4 * k + 5 := by omega
      simp [advance, destinations, top_par, show 4 * k + 6 + 1 = 4 * k + 7 by omega, h1, hsub, v₇,
        fresh (4 * k + 7) (by omega) (by omega)]
    apply Stops.step (r := ((4 * k + 5, 0), v₅))
    · have h1 : 2 ≤ 4 * k + 7 := by omega
      have hsub : 4 * k + 7 - 2 = 4 * k + 5 := by omega
      simp [advance, destinations, top_par, h1, hsub, v₅, v₇,
        fresh (4 * k + 5) (by omega) (by omega)]
    apply Stops.step (r := ((4 * k + 4, 0), v₄))
    · have h1 : 1 ≤ 4 * k + 5 := by omega
      have hsub : 4 * k + 5 - 1 = 4 * k + 4 := by omega
      simp [advance, destinations, top_par, h1, hsub, v₄, v₅, v₇,
        fresh (4 * k + 4) (by omega) (by omega)]
    apply Stops.step (r := ((4 * k + 2, 0), v₂))
    · have h1 : 2 ≤ 4 * k + 4 := by omega
      have hsub : 4 * k + 4 - 2 = 4 * k + 2 := by omega
      simp [advance, destinations, top_par, h1, hsub, v₂, v₄, v₅, v₇,
        fresh (4 * k + 2) (by omega) (by omega)]
    apply ih v₂
    · intro x hx
      simp only [v₂, v₄, v₅, v₇, Finset.mem_insert, Prod.mk.injEq, and_true,
        hrow x (by omega : x < 4 * k + 8)]
      omega
    · simp [v₂, v₄, v₅, v₇, h02]
    · have he : v₂ ∪ roof (4 * k + 4) = v ∪ roof (4 * k + 8) := by
        ext ⟨x, y⟩
        simp only [v₂, v₄, v₅, v₇, Finset.mem_insert, Finset.mem_union, mem_roof, Prod.mk.injEq]
        by_cases hy : y = 0
        · subst y
          by_cases hx : x < 4 * k + 8
          · rw [hrow x hx]
            omega
          · simp [show x ≠ 4 * k + 2 by omega, show x ≠ 4 * k + 4 by omega,
              show x ≠ 4 * k + 5 by omega, show x ≠ 4 * k + 7 by omega,
              show ¬ x < 4 * k + 4 by omega, hx]
        · simp [hy]
      rwa [he]

/-- The pawn leaves the completed roof by entering the first column of row one. -/
theorem enter_row_one (v : Finset Square) (h : (0, 1) ∉ v)
    (htail : Stops ((0, 1), insert (0, 1) v)) : Stops ((0, 2), v) := by
  apply Stops.step (r := ((0, 1), insert (0, 1) v))
  · simp [advance, destinations, label, h]
  · exact htail

end A324274
