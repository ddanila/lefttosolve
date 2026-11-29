import TopSweep

namespace A324274

open OMA.S_oeis_a324274

private theorem row_one_par (j r : ℕ) :
    label (4 * j + r, 1) % 2 = (if r % 4 ≤ 1 then 1 else 0) := by
  rw [label_parity]
  have h : (4 * j + r + 1) % 4 = (r + 1) % 4 := by omega
  rw [h]
  split <;> split <;> omega

/-- The first three visits within a row-one block. -/
theorem row_one_prefix (j : ℕ) (v : Finset Square)
    (hleft : ∀ x < 4 * j + 3, (x, 1) ∈ v ↔ x ≤ 4 * j)
    (htail : Stops ((4 * j + 1, 1),
      insert (4 * j + 1, 1) (insert (4 * j + 2, 1) v))) :
    Stops ((4 * j, 1), v) := by
  let v₂ := insert (4 * j + 2, 1) v
  let v₁ := insert (4 * j + 1, 1) v₂
  have h₂ : (4 * j + 2, 1) ∉ v := by rw [hleft _ (by omega)]; omega
  have h₁ : (4 * j + 1, 1) ∉ v := by rw [hleft _ (by omega)]; omega
  have hl₀ : (4 * j - 2, 1) ∈ v := (hleft _ (by omega)).2 (by omega)
  have hp₀ : label (4 * j, 1) % 2 = 1 := by simpa using row_one_par j 0
  apply Stops.step (r := ((4 * j + 2, 1), v₂))
  · by_cases h : 2 ≤ 4 * j <;>
      simp [advance, destinations, hp₀, row_one_par, h, hl₀, h₂, v₂]
  apply Stops.step (r := ((4 * j + 1, 1), v₁))
  · have hu : label (4 * j + 2, 0) % 2 = 0 := by
      rw [label_parity]
      have : (4 * j + 2 + 0) % 4 = 2 := by omega
      simp [this]
    have h : 1 ≤ 4 * j + 2 := by omega
    have hs : 4 * j + 2 - 1 = 4 * j + 1 := by omega
    simp [advance, destinations, row_one_par, hu, h, hs, h₁, v₁, v₂]
  exact htail

/-- Four visits within a row-one block, starting at its leftmost square. -/
theorem row_one_block (j : ℕ) (v : Finset Square)
    (hleft : ∀ x < 4 * j + 4, (x, 1) ∈ v ↔ x ≤ 4 * j)
    (htail : Stops ((4 * j + 3, 1),
      insert (4 * j + 3, 1) (insert (4 * j + 1, 1) (insert (4 * j + 2, 1) v)))) :
    Stops ((4 * j, 1), v) := by
  let v₂ := insert (4 * j + 2, 1) v
  let v₁ := insert (4 * j + 1, 1) v₂
  let v₃ := insert (4 * j + 3, 1) v₁
  have h₃ : (4 * j + 3, 1) ∉ v := by rw [hleft _ (by omega)]; omega
  have hl₁ : (4 * j - 1, 1) ∈ v := (hleft _ (by omega)).2 (by omega)
  apply row_one_prefix j v (fun x hx => hleft x (by omega))
  apply Stops.step (r := ((4 * j + 3, 1), v₃))
  · have hs : 4 * j + 1 + 2 = 4 * j + 3 := by omega
    by_cases h : 2 ≤ 4 * j + 1 <;>
      simp [advance, destinations, row_one_par, h, hl₁, hs, h₃, v₃, v₁, v₂]
  exact htail

/-- A visited top square makes the pawn continue into the next row-one block. -/
theorem row_one_next (j : ℕ) (v : Finset Square)
    (hup : (4 * j + 3, 0) ∈ v)
    (hleft : (4 * j + 2, 1) ∈ v)
    (hfresh : (4 * (j + 1), 1) ∉ v)
    (htail : Stops ((4 * (j + 1), 1), insert (4 * (j + 1), 1) v)) :
    Stops ((4 * j + 3, 1), v) := by
  have hp : label (4 * (j + 1), 1) % 2 = 1 := by simpa using row_one_par (j + 1) 0
  have hr : 4 * j + 3 + 1 = 4 * (j + 1) := by omega
  have hl : 4 * j + 3 - 1 = 4 * j + 2 := by omega
  have h : 1 ≤ 4 * j + 3 := by omega
  apply Stops.step (r := ((4 * (j + 1), 1), insert (4 * (j + 1), 1) v))
  · simp [advance, destinations, row_one_par, hup, hleft, hfresh, hp, hr, hl, h]
  · exact htail

/-- The visit set at the start of the next block. -/
def nextRowOne (j : ℕ) (v : Finset Square) : Finset Square :=
  insert (4 * (j + 1), 1)
    (insert (4 * j + 3, 1) (insert (4 * j + 1, 1) (insert (4 * j + 2, 1) v)))

theorem mem_nextRowOne_top (j x : ℕ) (v : Finset Square) :
    (x, 0) ∈ nextRowOne j v ↔ (x, 0) ∈ v := by
  simp [nextRowOne]

theorem mem_nextRowOne_row (j x : ℕ) (v : Finset Square) :
    (x, 1) ∈ nextRowOne j v ↔ (4 * j < x ∧ x ≤ 4 * (j + 1)) ∨ (x, 1) ∈ v := by
  simp only [nextRowOne, Finset.mem_insert, Prod.mk.injEq, and_true]
  by_cases h : (x, 1) ∈ v <;> simp [h]
  all_goals omega

theorem row_one_continue (j : ℕ) (v : Finset Square)
    (hleft : ∀ x < 4 * j + 4, (x, 1) ∈ v ↔ x ≤ 4 * j)
    (hup : (4 * j + 3, 0) ∈ v)
    (hfresh : (4 * (j + 1), 1) ∉ v)
    (htail : Stops ((4 * (j + 1), 1), nextRowOne j v)) :
    Stops ((4 * j, 1), v) := by
  apply row_one_block j v hleft
  apply row_one_next j
  · simpa using hup
  · simp
  · simp [hfresh]; omega
  · exact htail

/-- Iterate across all blocks whose exits are covered by the top-row visit set. -/
theorem row_one_sweep (n j : ℕ) (v : Finset Square)
    (hrow : ∀ x ≤ 4 * (j + n), (x, 1) ∈ v ↔ x ≤ 4 * j)
    (htop : ∀ i, j ≤ i → i < j + n → (4 * i + 3, 0) ∈ v)
    (finish : ∀ w : Finset Square,
      (∀ x, (x, 1) ∈ w ↔ (4 * j < x ∧ x ≤ 4 * (j + n)) ∨ (x, 1) ∈ v) →
      (∀ p : Square, p.2 ≠ 1 → (p ∈ w ↔ p ∈ v)) →
      Stops ((4 * (j + n), 1), w)) :
    Stops ((4 * j, 1), v) := by
  induction n generalizing j v with
  | zero =>
    apply finish v
    · simp
    · simp
  | succ n ih =>
    apply row_one_continue j v
    · exact fun x hx => hrow x (by omega)
    · exact htop j (by omega) (by omega)
    · rw [hrow _ (by omega)]
      omega
    apply ih (j + 1) (nextRowOne j v)
    · intro x hx
      rw [mem_nextRowOne_row, hrow x (by omega)]
      omega
    · intro i h₁ h₂
      rw [mem_nextRowOne_top]
      exact htop i (by omega) (by omega)
    · intro w hw hoff
      have he : j + 1 + n = j + (n + 1) := by omega
      rw [he]
      apply finish w
      · intro x
        rw [hw, mem_nextRowOne_row]
        by_cases h : (x, 1) ∈ v <;> simp [h]
        all_goals omega
      · rintro ⟨x, y⟩ hy
        rw [hoff _ hy]
        simp [nextRowOne, show y ≠ 1 from hy]

/-- A fresh top square takes priority over any horizontal move at the end of a block. -/
theorem row_one_exit (j : ℕ) (v : Finset Square)
    (hfresh : (4 * j + 3, 0) ∉ v)
    (htail : Stops ((4 * j + 3, 0), insert (4 * j + 3, 0) v)) :
    Stops ((4 * j + 3, 1), v) := by
  have hp : label (4 * j + 3, 0) % 2 = 1 := by
    rw [label_parity]
    have : (4 * j + 3 + 0) % 4 = 3 := by omega
    simp [this]
  apply Stops.step (r := ((4 * j + 3, 0), insert (4 * j + 3, 0) v))
  · simp [advance, destinations, row_one_par, hp, hfresh]
  · exact htail

end A324274
